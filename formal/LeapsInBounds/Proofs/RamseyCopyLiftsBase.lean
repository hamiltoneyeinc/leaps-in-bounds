import LeapsInBounds.Statements.Ramsey
import LeapsInBounds.Statements.ThreeColorRamsey
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin

/-!
# Six-copy Ramsey lower-bound framework and independence-certificate verifier

Pure-kernel Lean 4 formalization of:
- C. J. Beisel's six-copy multicolor Ramsey lift (November 29, 2026, Theorem 1,
  t = 6: `R(3, s, m + 3) >= 6n + 1` for `(s, m)`-graphs with `m >= 4`), and
- `jamesal1`'s ordered six-label Ramsey lift (`ramsey_records` v1.1.0,
  `proofs/ORDERED.md`, December 23, 2026: `R(5, k + 3) >= 6n + 1` for
  ordered-pentagon-free `(3, k)`-graphs),

together with a compact branch-and-clique-cover independence verifier (`IndepCert`)
and adapters to `LeapsInBounds.Ramsey.LowerBound` and
`LeapsInBounds.ThreeColorRamsey.LowerBound`.

Reference: Christopher Hamilton, *Formal Ramsey Theory Across Three Families* (v1.1.0),
Concept DOI 10.5281/zenodo.25574629,
https://github.com/hamiltoneyeinc/formal-ramsey-three-families-2026 (2026).
-/

namespace LeapsInBounds.Proofs.RamseyCopyLiftsBase

open Finset

structure CliqueGraph (N s t : ℕ) where
  red : Fin N → Fin N → Bool
  loopless : ∀ x, red x x = false
  symm : ∀ x y, red x y = red y x
  noRed : ∀ S : Finset (Fin N), S.card = s →
    ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → red x y = true)
  noBlue : ∀ T : Finset (Fin N), T.card = t →
    ¬ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → red x y = false)

structure Color3Graph (N k0 k1 k2 : ℕ) where
  col : Fin N → Fin N → Fin 3
  symm : ∀ x y, col x y = col y x
  noMono : ∀ i : Fin 3, ∀ S : Finset (Fin N),
    S.card = (if i = 0 then k0 else if i = 1 then k1 else k2) →
    ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → col x y = i)

def PentagonGood {n k : ℕ} (G : CliqueGraph n 3 k) : Prop :=
  ¬ ∃ a b c d e : Fin n, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    G.red a c = true ∧ G.red c e = true ∧ G.red e b = true ∧
    G.red b d = true ∧ G.red d a = true

namespace Copies

variable {n s k l : ℕ}

private theorem triangle (G : CliqueGraph n 3 k) (x y z : Fin n)
    (a : G.red x y = true) (b : G.red x z = true) (c : G.red y z = true) : False := by
  have ne : ∀ u v, G.red u v = true → u ≠ v := by
    rintro u _ h rfl
    simp [G.loopless] at h
  have hxy := ne x y a
  have hxz := ne x z b
  have hyz := ne y z c
  apply G.noRed {x,y,z} (by simp [hxy,hxz,hyz])
  have a' := (G.symm y x).trans a
  have b' := (G.symm z x).trans b
  have c' := (G.symm z y).trans c
  simp [a,b,c,a',b',c']

private theorem pull {α β : Type} [DecidableEq β] (f : α ↪ β)
    (R : β → β → Prop) {m : ℕ}
    (h : ∀ T : Finset β, T.card = m → ¬ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → R x y))
    (S : Finset α) (hs : S.card = m)
    (a : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R (f x) (f y)) : False := by
  apply h (S.image f) ((card_image_of_injective _ f.injective).trans hs)
  intro x hx y hy d
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  exact a u hu v hv (fun e => d (congrArg f e))

abbrev V (l n : ℕ) := Fin l × Fin n

structure Pattern (l : ℕ) where
  tie : Fin l → Fin l → Bool
  arc : Fin l → Fin l → Bool
  symm : ∀ i j, tie i j = tie j i
  diag : ∀ i, tie i i = false
  free : ∀ i j k, (tie i j → tie j k → tie i k → False) ∧
    (tie i j → arc j k → arc i k → False) ∧
    (arc i j → tie j k → arc i k → False) ∧
    (arc i j → arc j k → arc i k → False)

def five : Pattern 5 where
  tie i j := (i + 2 == j) || (j + 2 == i)
  arc i j := i + 1 == j
  symm := by decide
  diag := by decide
  free := by decide

def block (i : Fin 6) : Fin 2 := ⟨i.val / 3, by omega⟩
def pos (i : Fin 6) : Fin 3 := ⟨i.val % 3, by omega⟩

def six : Pattern 6 where
  tie i j := block i != block j
  arc i j := block i == block j && pos i + 1 == pos j
  symm := by decide
  diag := by decide
  free := by decide

def edge (P : Pattern l) (x y : V l n) : Bool :=
  if x.2 < y.2 then P.arc x.1 y.1 else
  if y.2 < x.2 then P.arc y.1 x.1 else P.tie x.1 y.1

theorem flip (P : Pattern l) (x y : V l n) : edge P x y = edge P y x := by
  unfold edge
  rcases lt_trichotomy x.2 y.2 with h|h|h
  · simp [h,not_lt.mpr h.le]
  · simp [h,P.symm x.1 y.1]
  · simp [h,not_lt.mpr h.le]

private theorem noTriangle (P : Pattern l) (x y z : V l n)
    (a : edge P x y) (b : edge P x z) (c : edge P y z) : False := by
  have sorted (u v w : V l n) (h : u.2 ≤ v.2) (g : v.2 ≤ w.2)
      (r : edge P u v) (t : edge P u w) (q : edge P v w) : False := by
    obtain ⟨s₀,s₁,s₂,s₃⟩ := P.free u.1 v.1 w.1
    simp only [edge, not_lt.mpr h, not_lt.mpr g, not_lt.mpr (h.trans g),
      ite_false] at r t q
    rcases h.eq_or_lt with h|h <;> rcases g.eq_or_lt with g|g
    · simp only [h,g,lt_self_iff_false,ite_false] at r t q
      exact s₀ r q t
    · rw [ite_eq_right (not_lt.mpr h.ge)] at r
      rw [ite_eq_left g] at q
      rw [ite_eq_left (h.trans_lt g)] at t
      exact s₁ r q t
    · rw [ite_eq_left h] at r
      rw [ite_eq_right (not_lt.mpr g.ge)] at q
      rw [ite_eq_left (h.trans_eq g)] at t
      exact s₂ r q t
    · rw [ite_eq_left h] at r
      rw [ite_eq_left g] at q
      rw [ite_eq_left (h.trans g)] at t
      exact s₃ r q t
  have a' := (flip P y x).trans a
  have b' := (flip P z x).trans b
  have c' := (flip P z y).trans c
  rcases le_total x.2 y.2 with h|h
  · rcases le_total y.2 z.2 with g|g
    · exact sorted x y z h g a b c
    rcases le_total x.2 z.2 with f|f
    · exact sorted x z y f g b a c'
    exact sorted z x y f h b' c' a
  rcases le_total x.2 z.2 with g|g
  · exact sorted y x z h g a' c b
  rcases le_total y.2 z.2 with f|f
  · exact sorted y z x f g c a' b'
  exact sorted z y x f h c' b' a'

/-- Equal labels would give two vertices with identical old neighborhoods.
Among the other three vertices at most one could miss that neighborhood. -/
private theorem distinct (P : Pattern l) (G : CliqueGraph n 3 k)
    (S : Finset (V l n)) (hs : S.card = 5)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.red x.2 y.2 || edge P x y) :
    Set.InjOn Prod.snd (S : Set (V l n)) := by
  intro u hu v hv e
  change u.2 = v.2 at e
  by_contra d
  have uv := h u hu v hv d
  simp only [e,G.loopless,Bool.false_or] at uv
  let T := (S.erase u).erase v
  have ht : T.card = 3 := by
    unfold T
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm d,hv⟩),
      card_erase_of_mem hu,hs]
  have old (x : V l n) (hx : x ∈ T) : G.red u.2 x.2 = true := by
    obtain ⟨xv,hx⟩ := mem_erase.mp hx
    obtain ⟨xu,hx⟩ := mem_erase.mp hx
    have a := h u hu x hx xu.symm
    have b := h v hv x hx xv.symm
    by_contra! p
    rw [← e] at b
    simp [p] at a b
    exact noTriangle P u v x uv a b
  have fresh (x : V l n) (hx : x ∈ T) (y : V l n) (hy : y ∈ T)
      (xy : x ≠ y) : edge P x y := by
    have sub : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    rcases Bool.or_eq_true_iff.mp (h x (sub hx) y (sub hy) xy) with r|r
    · exact (triangle G _ _ _ (old x hx) (old y hy) r).elim
    exact r
  obtain ⟨x,y,z,xy,xz,yz,he⟩ := card_eq_three.mp ht
  have hx : x ∈ T := by simp [he]
  have hy : y ∈ T := by simp [he]
  have hz : z ∈ T := by simp [he]
  exact noTriangle P x y z (fresh x hx y hy xy) (fresh x hx z hz xz) (fresh y hy z hz yz)

private def hit (P : Pattern l) (i j k : Fin l) : Bool :=
  P.arc i j || P.arc i k || P.arc j k

private def firstFour (P : Pattern l) (a b c d : Fin l) : Bool :=
  hit P a b c && hit P a b d && hit P a c d && hit P b c d

private def lastVertex (P : Pattern l) (a b c d e : Fin l) : Bool :=
  hit P a b e && hit P a c e && hit P a d e && hit P b c e && hit P b d e && hit P c d e

private theorem coverFive : ∀ a b c d, firstFour five a b c d →
    ∀ e, lastVertex five a b c d e → False := by
  decide +kernel

private theorem coverSix : ∀ a b c d, firstFour six a b c d →
    ∀ e, lastVertex six a b c d e →
    (six.arc a c || six.arc c e || six.arc b e || six.arc b d || six.arc a d) = false := by
  decide +kernel

private theorem noFive (P : Pattern l) (G : CliqueGraph n 3 k)
    (forbid : ∀ a b c d, firstFour P a b c d → ∀ e, lastVertex P a b c d e →
      (P.arc a c || P.arc c e || P.arc b e || P.arc b d || P.arc a d) = false ∧ PentagonGood G)
    (S : Finset (V l n)) (hs : S.card = 5)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.red x.2 y.2 || edge P x y) : False := by
  let B := S.image Prod.snd
  have hb : B.card = 5 := (card_image_iff.mpr (distinct P G S hs h)).trans hs
  let f := B.orderEmbOfFin hb
  have lift (i : Fin 5) : ∃ a : Fin l, (a, f i) ∈ S := by
    obtain ⟨⟨a,x⟩,ha,r⟩ := mem_image.mp (B.orderEmbOfFin_mem hb i)
    exact ⟨a,by rw [← show x = f i from r]; exact ha⟩
  choose g hg using lift
  have pair (i j : Fin 5) (lt : i < j) : G.red (f i) (f j) || P.arc (g i) (g j) := by
    have m := f.strictMono lt
    have p := h _ (hg i) _ (hg j) (fun q => m.ne (congrArg Prod.snd q))
    simpa [edge,m,not_lt.mpr m.le] using p
  have triple (i j t : Fin 5) (ij : i < j) (jt : j < t) : hit P (g i) (g j) (g t) := by
    by_contra! bad
    simp [hit] at bad
    obtain ⟨⟨p,q⟩,r⟩ := bad
    exact triangle G _ _ _ (by simpa [p] using pair i j ij)
      (by simpa [q] using pair i t (ij.trans jt)) (by simpa [r] using pair j t jt)
  have hc : firstFour P (g 0) (g 1) (g 2) (g 3) ∧ lastVertex P (g 0) (g 1) (g 2) (g 3) (g 4) := by
    simp only [firstFour,lastVertex,Bool.and_eq_true]
    repeat' first | constructor | exact triple _ _ _ (by decide) (by decide)
  obtain ⟨p,q⟩ := forbid _ _ _ _ hc.1 _ hc.2
  simp only [Bool.or_eq_false_iff] at p
  obtain ⟨⟨⟨⟨ac,ce⟩,be⟩,bd⟩,ad⟩ := p
  apply q
  refine ⟨f 0,f 1,f 2,f 3,f 4,f.strictMono (by decide),f.strictMono (by decide),
    f.strictMono (by decide),f.strictMono (by decide),?_,?_,?_,?_,?_⟩
  · simpa [ac] using pair 0 2 (by decide)
  · simpa [ce] using pair 2 4 (by decide)
  · rw [G.symm]; simpa [be] using pair 1 4 (by decide)
  · simpa [bd] using pair 1 3 (by decide)
  · rw [G.symm]; simpa [ad] using pair 0 3 (by decide)

def layers (T : Finset (V l n)) (x : Fin n) : Finset (Fin l) :=
  univ.filter (fun i => (i,x) ∈ T)

@[simp] theorem mem_layers {T : Finset (V l n)} {x : Fin n} {i : Fin l} :
    i ∈ layers T x ↔ (i,x) ∈ T := by simp [layers]

private theorem count (T : Finset (V l n)) :
    T.card = ∑ x ∈ T.image Prod.snd, (layers T x).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := T.image Prod.snd)
    (s := T) (fun _ hx => mem_image_of_mem _ hx)]
  refine sum_congr rfl fun x _ => ?_
  apply card_bij (fun p _ => p.1)
  · rintro ⟨i,y⟩ h
    exact mem_layers.mpr (by rw [← (mem_filter.mp h).2]; exact (mem_filter.mp h).1)
  · intro p hp q hq e
    exact Prod.ext e ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  · exact fun i hi => ⟨(i,x),mem_filter.mpr ⟨mem_layers.mp hi,rfl⟩,rfl⟩

private structure Avoids (P : Pattern l) (T : Finset (V l n)) : Prop where
  same : ∀ x, ∀ i ∈ layers T x, ∀ j ∈ layers T x, P.tie i j = false
  diff : ∀ x y, x < y → ∀ i ∈ layers T x, ∀ j ∈ layers T y, P.arc i j = false

private theorem blue (P : Pattern l) (G : CliqueGraph n s k)
    (bound : ∀ T : Finset (V l n), (T.image Prod.snd).card < k → Avoids P T → T.card < k + 3)
    (T : Finset (V l n)) (ht : T.card = k + 3)
    (h : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (G.red x.2 y.2 || edge P x y) = false) : False := by
  have proj : (T.image Prod.snd).card < k := by
    by_contra! hle
    obtain ⟨B,hb,hc⟩ := exists_subset_card_eq hle
    apply G.noBlue B hc
    intro x hx y hy d
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (hb hx)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (hb hy)
    exact (Bool.or_eq_false_iff.mp (h u hu v hv (fun e => d (congrArg Prod.snd e)))).1
  apply (ne_of_lt (bound T proj ?_)) ht
  constructor
  · intro x i hi j hj
    by_cases d : i = j
    · exact d ▸ P.diag i
    have a := (Bool.or_eq_false_iff.mp (h _ (mem_layers.mp hi) _ (mem_layers.mp hj)
      (fun e => d (congrArg Prod.fst e)))).2
    simpa [edge] using a
  · intro x y lt i hi j hj
    have a := (Bool.or_eq_false_iff.mp (h _ (mem_layers.mp hi) _ (mem_layers.mp hj)
      (fun e => lt.ne (congrArg Prod.snd e)))).2
    simpa [edge,lt] using a

private theorem fiveBound (T : Finset (V 5 n)) (small : (T.image Prod.snd).card < k)
    (h : Avoids five T) : T.card < k + 3 := by
  let B := T.image Prod.snd
  let D := B.filter (fun x => 1 < (layers T x).card)
  have pair (x : Fin n) (hx : 1 < (layers T x).card) :
      ∃ i, i ∈ layers T x ∧ i + 1 ∈ layers T x := by
    obtain ⟨i,hi,j,hj,d⟩ := one_lt_card.mp hx
    have adj : ∀ a b, a ≠ b → five.tie a b = false → a + 1 = b ∨ b + 1 = a := by decide
    rcases adj i j d (h.same x i hi j hj) with e|e
    · exact ⟨i,hi,e.symm ▸ hj⟩
    · exact ⟨j,hj,e.symm ▸ hi⟩
  have size (x : Fin n) : (layers T x).card ≤ 2 := by
    by_cases hx : 1 < (layers T x).card
    · obtain ⟨i,hi,hj⟩ := pair x hx
      refine le_trans (card_le_card (t := {i,i+1}) ?_) card_le_two
      intro j hj'
      have only : ∀ a b, five.tie a b = false → five.tie (a+1) b = false →
          b = a ∨ b = a+1 := by decide
      simpa using only i j (h.same x _ hi _ hj') (h.same x _ hj _ hj')
    omega
  have limit : D.card ≤ 3 := by
    by_contra! large
    obtain ⟨A,sub,ha⟩ := exists_subset_card_eq (show 4 ≤ D.card from large)
    let f := A.orderEmbOfFin ha
    have pairs (i : Fin 4) := pair (f i) (mem_filter.mp (sub (A.orderEmbOfFin_mem ha i))).2
    choose g hg using pairs
    let ok := fun i j => !five.arc i j && !five.arc (i+1) j && !five.arc i (j+1)
    have step (i j : Fin 4) (lt : i < j) : ok (g i) (g j) := by
      have a := h.diff _ _ (f.strictMono lt)
      simp [ok,a _ (hg i).1 _ (hg j).1,a _ (hg i).2 _ (hg j).1,a _ (hg i).1 _ (hg j).2]
    have impossible : ∀ a b c d, ok a b → ok a c → ok a d → ok b c → ok b d → ok c d → False := by
      unfold ok
      decide
    exact impossible _ _ _ _ (step 0 1 (by decide)) (step 0 2 (by decide)) (step 0 3 (by decide))
      (step 1 2 (by decide)) (step 1 3 (by decide)) (step 2 3 (by decide))
  have total : T.card ≤ B.card + D.card := by
    rw [count]
    calc
      _ ≤ ∑ x ∈ B, (1 + if 1 < (layers T x).card then 1 else 0 : ℕ) := by
        refine sum_le_sum fun x _ => ?_
        have := size x
        split <;> omega
      _ = _ := by simp [D,sum_add_distrib,sum_boole]
  unfold B at total
  omega

private theorem sixBound (hk : 4 ≤ k) (T : Finset (V 6 n))
    (small : (T.image Prod.snd).card < k) (h : Avoids six T) : T.card < k + 3 := by
  let B := T.image Prod.snd
  let f := fun x => (layers T x).card
  have blocks (x : Fin n) : ∃ b, ∀ i ∈ layers T x, block i = b := by
    by_cases hx : (layers T x).Nonempty
    · obtain ⟨j,hj⟩ := hx
      exact ⟨block j, fun i hi => by simpa [six] using h.same x i hi j hj⟩
    exact ⟨0,fun i hi => (hx ⟨i,hi⟩).elim⟩
  choose b hb using blocks
  have inj (x : Fin n) : Set.InjOn pos (layers T x : Set (Fin 6)) := by
    intro i hi j hj eq
    have unique : ∀ i j, block i = block j → pos i = pos j → i = j := by decide
    exact unique i j ((hb x i hi).trans (hb x j hj).symm) eq
  have cap (A : Finset (Fin 3)) : A.card ≤ 3 := by
    simpa using card_le_univ A
  have size (x) : f x ≤ 3 := by
    have p := cap ((layers T x).image pos)
    rwa [card_image_iff.mpr (inj x)] at p
  have across (x y) (lt : x < y) (e : b x = b y) : f x + f y ≤ 3 := by
    let shift : Fin 3 → Fin 3 := fun i => i + 1
    have mono : Function.Injective shift := by
      intro i j
      exact (show ∀ i j : Fin 3, i + 1 = j + 1 → i = j by decide) i j
    have dis : Disjoint (((layers T x).image pos).image shift) ((layers T y).image pos) := by
      rw [disjoint_left]
      intro z hz hz'
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
      obtain ⟨j,hj,r⟩ := mem_image.mp hz'
      have q := h.diff x y lt i hi j hj
      simp [six,hb x i hi,hb y j hj,e,r,shift] at q
    have p := cap ((((layers T x).image pos).image shift) ∪ ((layers T y).image pos))
    rwa [card_union_of_disjoint dis,card_image_of_injective _ mono,
      card_image_iff.mpr (inj x),card_image_iff.mpr (inj y)] at p
  have same (x y) (d : x ≠ y) (e : b x = b y) : f x + f y ≤ 3 := by
    rcases lt_or_gt_of_ne d with lt|lt
    · exact across x y lt e
    rw [add_comm]
    exact across y x lt e.symm
  let D := B.filter (fun x => 1 < f x)
  let E := B.filter (fun x => 2 < f x)
  have lim : D.card ≤ 2 := by
    have u : Set.InjOn b (D : Set (Fin n)) := by
      intro x hx y hy e
      have p := (mem_filter.mp hx).2
      have q := (mem_filter.mp hy).2
      by_contra d
      have := same x y d e
      omega
    simpa [card_image_iff.mpr u] using card_le_univ (D.image b)
  have total : T.card ≤ B.card + D.card + E.card := by
    rw [count]
    calc
      _ ≤ ∑ x ∈ B, (1 + (if 1 < f x then 1 else 0) + (if 2 < f x then 1 else 0) : ℕ) := by
        refine sum_le_sum fun x _ => ?_
        change f x ≤ _
        have := size x
        split_ifs <;> omega
      _ = _ := by simp [D,E,sum_add_distrib,sum_boole]
  change B.card < k at small
  by_cases he : 1 < E.card
  · obtain ⟨x,hx,y,hy,d⟩ := one_lt_card.mp he
    have p := (mem_filter.mp hx).2
    have q := (mem_filter.mp hy).2
    have ne : b x ≠ b y := fun w => by have := same x y d w; omega
    have sub : B ⊆ {x,y} := by
      intro z hz
      obtain ⟨⟨i,j⟩,hi,rfl⟩ := mem_image.mp hz
      have t : 0 < f j := card_pos.mpr ⟨i,mem_layers.mpr hi⟩
      change j ∈ ({x,y} : Finset _)
      simp only [mem_insert,mem_singleton]
      by_contra! r
      rcases show b j = b x ∨ b j = b y by omega with w|w
      · have := same j x r.1 w
        omega
      have := same j y r.2 w
      omega
    have ub := (card_le_card sub).trans card_le_two
    have ue : E.card ≤ B.card := card_le_card (filter_subset _ _)
    omega
  omega

private def merged (P : Pattern l) (G : CliqueGraph n 3 k)
    (bound : ∀ T : Finset (V l n), (T.image Prod.snd).card < k → Avoids P T → T.card < k + 3)
    (forbid : ∀ a b c d, firstFour P a b c d → ∀ e, lastVertex P a b c d e →
      (P.arc a c || P.arc c e || P.arc b e || P.arc b d || P.arc a d) = false ∧ PentagonGood G) :
    CliqueGraph (l * n) 5 (k+3) :=
  let f : Fin (l*n) ↪ V l n := finProdFinEquiv.symm.toEmbedding
  { red := fun x y => G.red (f x).2 (f y).2 || edge P (f x) (f y)
    loopless := fun x => by simp [edge,P.diag,G.loopless]
    symm := fun x y => by rw [G.symm,flip]
    noRed := pull f (fun x y => (G.red x.2 y.2 || edge P x y) = true) (noFive P G forbid)
    noBlue := pull f (fun x y => (G.red x.2 y.2 || edge P x y) = false) (blue P G bound) }

private def paint (G : CliqueGraph n s k) (x y : V 6 n) : Fin 3 :=
  if G.red x.2 y.2 then 1 else if edge six x y then 0 else 2

private theorem colorBound (G : CliqueGraph n s k) (hk : 4 ≤ k) (i : Fin 3)
    (T : Finset (V 6 n)) (ht : T.card = (if i = 0 then 3 else if i = 1 then s else k+3))
    (h : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → paint G x y = i) : False := by
  fin_cases i
  · have aux (x) (hx : x ∈ T) (y) (hy : y ∈ T) (d : x ≠ y) : edge six x y := by
      have t := h x hx y hy d
      unfold paint at t
      split_ifs at t <;> first | assumption | contradiction
    obtain ⟨a,b,c,ab,ac,bc,e⟩ := card_eq_three.mp (show T.card = 3 from ht)
    have ha : a ∈ T := by simp [e]
    have hb : b ∈ T := by simp [e]
    have hc : c ∈ T := by simp [e]
    exact noTriangle six a b c (aux _ ha _ hb ab) (aux _ ha _ hc ac) (aux _ hb _ hc bc)
  · have old (x) (hx : x ∈ T) (y) (hy : y ∈ T) (d : x ≠ y) : G.red x.2 y.2 := by
      have t := h x hx y hy d
      unfold paint at t
      split_ifs at t <;> first | assumption | contradiction
    have inj : Set.InjOn Prod.snd (T : Set (V 6 n)) := by
      intro x hx y hy eq
      by_contra d
      have := old x hx y hy d
      rw [show x.2 = y.2 from eq,G.loopless] at this
      contradiction
    apply G.noRed (T.image Prod.snd) ((card_image_iff.mpr inj).trans ht)
    intro x hx y hy d
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact old a ha b hb (fun e => d (congrArg Prod.snd e))
  · apply blue six G (sixBound hk) T ht
    intro x hx y hy d
    have t := h x hx y hy d
    unfold paint at t
    split_ifs at t <;> first | contradiction | simp_all

end Copies

open Copies

theorem r_5_k_add_3_five_copy (k n : ℕ) (_hk : 3 ≤ k) (h : Nonempty (CliqueGraph n 3 k)) :
    Nonempty (CliqueGraph (5 * n) 5 (k + 3)) := by
  obtain ⟨G⟩ := h
  exact ⟨merged five G fiveBound fun a b c d p e q => (coverFive a b c d p e q).elim⟩

theorem r_3_s_m_add_3_six_copy (s m n : ℕ) (hm : 4 ≤ m) (h : Nonempty (CliqueGraph n s m)) :
    Nonempty (Color3Graph (6 * n) 3 s (m + 3)) := by
  obtain ⟨G⟩ := h
  let f : Fin (6*n) ↪ V 6 n := finProdFinEquiv.symm.toEmbedding
  exact ⟨{ col := fun x y => paint G (f x) (f y)
           symm := fun x y => by unfold paint; rw [G.symm,Copies.flip]
           noMono := fun i => pull f (fun x y => paint G x y = i) (colorBound G hm i) }⟩

theorem r_5_k_add_3_six_copy_pentagon (k n : ℕ) (hk : 4 ≤ k)
    (G : CliqueGraph n 3 k) (good : PentagonGood G) :
    Nonempty (CliqueGraph (6 * n) 5 (k + 3)) :=
  ⟨merged six G (sixBound hk) fun a b c d p e q => ⟨coverSix a b c d p e q,good⟩⟩


def CliqueGraph.toSimpleGraph {N r s : ℕ} (G : CliqueGraph N r s) : SimpleGraph (Fin N) where
  Adj x y := G.red x y = true
  symm := ⟨fun x y h => (G.symm y x).trans h⟩
  loopless := ⟨fun x h => by simp [G.loopless] at h⟩

theorem CliqueGraph.toLowerBound {N r s : ℕ} (G : CliqueGraph N r s) :
    LeapsInBounds.Ramsey.LowerBound r s (N + 1) := by
  refine ⟨G.toSimpleGraph, ?_, ?_⟩
  · intro S hS
    exact G.noRed S hS.2 fun x hx y hy hxy => hS.1 hx hy hxy
  · intro T hT
    exact G.noBlue T hT.2 fun x hx y hy hxy => by
      have h := (hT.1 hx hy hxy).2
      change ¬ G.red x y = true at h
      exact Bool.eq_false_iff.mpr h

theorem Color3Graph.toLowerBound {N r s t : ℕ} (C : Color3Graph N r s t) :
    LeapsInBounds.ThreeColorRamsey.LowerBound r s t (N + 1) := by
  have step (i : Fin 3) (k : ℕ) (hk : k = (if i = 0 then r else if i = 1 then s else t)) :
      ¬ LeapsInBounds.ThreeColorRamsey.HasMonoClique N C.col i k := by
    rintro ⟨S, hcard, hS⟩
    refine C.noMono i S (hcard.trans hk) fun x hx y hy hxy => ?_
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact hS x hx y hy hlt
    · exact (C.symm x y).trans (hS y hy x hx hgt)
  exact ⟨C.col, step 0 r rfl, step 1 s rfl, step 2 t rfl⟩

inductive IndepCert where
  | leaf (pairs : ℕ)
  | branch (u : ℕ) (take skip : IndepCert)

namespace IndepCert

private def cut (s r : ℕ) := s ^^^ (s &&& r)

private theorem keep {s r x : ℕ} (a : s.testBit x) (b : r.testBit x = false) :
    (cut s r).testBit x := by simp [cut,Nat.testBit_xor,Nat.testBit_and,a,b]

private theorem keepOther {s u x : ℕ} (a : s.testBit x) (d : x ≠ u) :
    (cut s (2^u)).testBit x :=
  keep a (by simp [d.symm])

/-- Check that at most k cliques of size one or two cover all remaining bits. -/
private def cover (adj : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, s, _ => s == 0
  | k+1, s, pairs =>
    let u := pairs &&& 63
    let v := (pairs >>> 6) &&& 63
    (u == v || (adj u).testBit v) &&
      cover adj k (cut (cut s (2^u)) (2^v)) (pairs >>> 12)

/-- The parameter k is an inclusive upper bound on the independence number. -/
def check (adj : ℕ → ℕ) : IndepCert → ℕ → ℕ → Bool
  | .leaf pairs, s, k => cover adj k s pairs
  | .branch u take skip, s, k =>
    let rest := cut s (2^u)
    k != 0 && check adj take (cut rest (adj u)) (k-1) && check adj skip rest k

variable {adj : ℕ → ℕ} {s k : ℕ}

private theorem coverSound {pairs : ℕ} (ok : cover adj k s pairs)
    (T : Finset ℕ) (sub : ∀ x ∈ T, s.testBit x)
    (free : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (adj x).testBit y = false) : T.card ≤ k := by
  induction k generalizing pairs s T with
  | zero =>
    simp [cover] at ok
    simp [ok] at sub
    rw [show T = ∅ by ext x; simp [sub x]]
    exact le_rfl
  | succ k ih =>
    let u := pairs &&& 63
    let v := (pairs >>> 6) &&& 63
    rw [cover, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
    let A := (T.erase u).erase v
    have incl : A ⊆ T := (erase_subset _ _).trans (erase_subset _ _)
    have bound : A.card ≤ k := by
      apply ih ok.2 A _ (fun x hx y hy => free x (incl hx) y (incl hy))
      intro x hx
      obtain ⟨xv,ha⟩ := mem_erase.mp hx
      exact keepOther (keepOther (sub x (incl hx)) (mem_erase.mp ha).1) xv
    unfold A at bound
    by_cases hu : u ∈ T
    · have hv : v ∉ T.erase u := by
        intro h
        obtain ⟨d,hv⟩ := mem_erase.mp h
        have r : (adj u).testBit v := ok.1.resolve_left d.symm
        exact Bool.false_ne_true ((free u hu v hv d.symm).symm.trans r)
      rw [erase_eq_of_notMem hv,card_erase_of_mem hu] at bound
      omega
    rw [erase_eq_of_notMem hu] at bound
    by_cases hv : v ∈ T
    · rw [card_erase_of_mem hv] at bound
      omega
    rw [erase_eq_of_notMem hv] at bound
    omega

/-- Every independent subset of the checked mask has at most k elements. -/
theorem sound {c : IndepCert} (ok : c.check adj s k)
    (T : Finset ℕ) (sub : ∀ x ∈ T, s.testBit x)
    (free : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (adj x).testBit y = false) : T.card ≤ k := by
  induction c generalizing T s k with
  | leaf pairs => exact coverSound (pairs := pairs) (by rwa [check] at ok) T sub free
  | branch u take skip takeIH skipIH =>
    rw [check, Bool.and_eq_true, Bool.and_eq_true, bne_iff_ne] at ok
    by_cases hu : u ∈ T
    · have bound : (T.erase u).card ≤ k-1 := by
        apply takeIH ok.1.2 _ _ (fun x hx y hy => free x (mem_of_mem_erase hx) y (mem_of_mem_erase hy))
        intro x hx
        obtain ⟨d,hx⟩ := mem_erase.mp hx
        exact keep (keepOther (sub x hx) d) (free u hu x hx d.symm)
      rw [card_erase_of_mem hu] at bound
      have := ok.1.1
      omega
    exact skipIH ok.2 T (fun x hx => keepOther (sub x hx) (fun d => hu (d ▸ hx))) free

end IndepCert

namespace Witness

/-- Adjacency rows are stored in consecutive 64-bit words. -/
def row (a x : ℕ) := (a >>> (64*x)) &&& 0xffffffffffffffff

/-- Read the tree from the low bits. A branch stores an eight-bit pivot and
the bit length of the take subtree in the next sixteen bits. A leaf stores
64 plus the number of pairs, followed by those pairs. -/
def unpack : ℕ → ℕ → IndepCert
  | 0, _ => .leaf 0
  | d+1, bits =>
    let tag := bits &&& 255
    if tag < 64 then .branch tag (unpack d (bits >>> 24))
      (unpack d (bits >>> (24 + ((bits >>> 8) &&& 0xffff))))
    else .leaf ((bits >>> 8) &&& (2^(12*(tag-64))-1))

private def below (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && below p n

private theorem atIndex {p : ℕ → Bool} {n i : ℕ} (ok : below p n) (lt : i < n) :
    p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [below,Bool.and_eq_true] at ok
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|h
    · exact ok.1
    exact ih ok.2 h

def graphTest (a n : ℕ) : Bool :=
  below (fun x => !(row a x).testBit x && below (fun y =>
    ((row a x).testBit y == (row a y).testBit x) &&
    (!(row a x).testBit y || (row a x &&& row a y) == 0)) n) n

/-- For b < c < d with edge bd, a forbidden pentagon needs a common
neighbor of c,d below b and a common neighbor of b,c above d. -/
def starTest (a n : ℕ) : Bool :=
  below (fun d => below (fun b =>
    !(row a b).testBit d || below (fun c =>
      decide (c ≤ b) || (row a c &&& row a d) % (2^b) == 0 ||
      (row a b &&& row a c) >>> (d+1) == 0) d) d) n

variable {a n k : ℕ}

def graph (a n k : ℕ) (g : graphTest a n) (cert : IndepCert)
    (bound : cert.check (row a) (2^n-1) k) : CliqueGraph n 3 (k+1) where
  red x y := (row a x.val).testBit y.val
  loopless x := by
    exact (Bool.not_eq_true' _).mp (Bool.and_eq_true_iff.mp (atIndex g x.isLt)).1
  symm x y := by
    have r := atIndex (Bool.and_eq_true_iff.mp (atIndex g x.isLt)).2 y.isLt
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp r).1
  noRed S hs h := by
    obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp hs
    have hx : x ∈ ({x,y,z} : Finset _) := by simp
    have hy : y ∈ ({x,y,z} : Finset _) := by simp
    have hz : z ∈ ({x,y,z} : Finset _) := by simp
    have r := atIndex (Bool.and_eq_true_iff.mp (atIndex g x.isLt)).2 y.isLt
    have dis := (Bool.and_eq_true_iff.mp r).2
    simp [h _ hx _ hy xy] at dis
    have bit := congrArg (fun m : ℕ => m.testBit z.val) dis
    simp [Nat.testBit_and,h _ hx _ hz xz,h _ hy _ hz yz] at bit
  noBlue T ht h := by
    have cap : (T.image Fin.val).card ≤ k := by
      apply IndepCert.sound bound
      · intro x hx
        obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        simp [Nat.testBit_two_pow_sub_one]
      intro x hx y hy d
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact h i hi j hj (fun e => d (congrArg Fin.val e))
    rw [card_image_of_injective _ Fin.val_injective,ht] at cap
    omega

theorem good {g : graphTest a n} {cert : IndepCert} {bound : cert.check (row a) (2^n-1) k}
    (ok : starTest a n) : PentagonGood (graph a n k g cert bound) := by
  let G := graph a n k g cert bound
  rintro ⟨x,b,c,d,e,xb,bc,cd,de,xc,ce,eb,bd,dx⟩
  have cx := (G.symm c x).trans xc
  have be := (G.symm b e).trans eb
  simp only [G,graph] at cx be bd ce dx
  have rd := atIndex ok d.isLt
  have r := atIndex rd (Fin.lt_def.mp (bc.trans cd))
  have p := atIndex ((Bool.or_eq_true_iff.mp r).resolve_left (by simp [bd])) (Fin.lt_def.mp cd)
  rw [Bool.or_eq_true,Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at p
  rcases p with (h|h)|h
  · exact (not_le_of_gt (Fin.lt_def.mp bc)) (of_decide_eq_true h)
  · have bit := congrArg (fun m : ℕ => m.testBit x.val) h
    simp [Nat.testBit_mod_two_pow,Nat.testBit_and,Fin.lt_def.mp xb,cx,dx] at bit
  have bit := congrArg (fun m : ℕ => m.testBit (e.val-(d.val+1))) h
  have de' : d.val+1 ≤ e.val := Fin.lt_def.mp de
  simp [Nat.testBit_shiftRight,Nat.add_sub_of_le de',Nat.testBit_and,be,ce] at bit


end Witness

end LeapsInBounds.Proofs.RamseyCopyLiftsBase
