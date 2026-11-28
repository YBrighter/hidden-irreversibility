import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Finset.Lattice.Fold

/-! P10-R03 Theorem 5, fixed public version eb8cfe895a19ddb7b58b123e7747e0164a1f830b.
All arithmetic is over ℝ; words have arbitrary finite length. -/
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace LF03

abbrev Kernel (S : Type*) := S → S → ℝ
abbrev Sensor (S A : Type*) := S → A → ℝ

def RowSum {S : Type*} [Fintype S] (P : Kernel S) : Prop := ∀ i, ∑ j, P i j = 1
def Stationary {S : Type*} [Fintype S] (π : S → ℝ) (P : Kernel S) : Prop :=
  ∀ j, ∑ i, π i * P i j = π j
def SensorOK {S A : Type*} [Fintype A] (E : Sensor S A) : Prop :=
  (∀ i a, 0 ≤ E i a) ∧ (∀ i, ∑ a, E i a = 1)
def Normalized {S : Type*} [Fintype S] (π : S → ℝ) : Prop := ∑ i, π i = 1

def act {S : Type*} [Fintype S] (P : Kernel S) (v : S → ℝ) (i : S) : ℝ :=
  ∑ j, P i j * v j

def step {S A : Type*} [Fintype S] (P : Kernel S) (E : Sensor S A) (a : A)
    (v : S → ℝ) (i : S) : ℝ := E i a * act P v i

def run {S A : Type*} [Fintype S] (P : Kernel S) (E : Sensor S A) (w : List A)
    (v : S → ℝ) : S → ℝ := w.foldr (step P E) v

def prob {S A : Type*} [Fintype S] (P : Kernel S) (E : Sensor S A) (u : S → ℝ)
    (w : List A) : ℝ := ∑ i, u i * run P E w (fun _ => 1) i

def next {S A : Type*} [Fintype S] (P : Kernel S) (E : Sensor S A) (u : S → ℝ)
    (a : A) (j : S) : ℝ := ∑ i, u i * E i a * P i j

def Reversible {S A : Type*} [Fintype S] (P : Kernel S) (E : Sensor S A) (π : S → ℝ) : Prop :=
  ∀ w, prob P E π w = prob P E π w.reverse

section Words
variable {S A : Type*} [Fintype S]
variable (P : Kernel S) (E : Sensor S A)

@[simp] theorem run_nil (v : S → ℝ) : run P E [] v = v := rfl
@[simp] theorem run_cons (a : A) (w : List A) (v : S → ℝ) :
    run P E (a :: w) v = step P E a (run P E w v) := rfl

theorem run_append (w z : List A) (v : S → ℝ) :
    run P E (w ++ z) v = run P E w (run P E z v) := List.foldr_append

@[simp] theorem prob_nil (u : S → ℝ) : prob P E u [] = ∑ i, u i := by
  simp [prob]

theorem act_one (hP : RowSum P) : act P (fun _ => 1) = fun _ => 1 := by
  funext i
  simpa [act] using hP i

theorem prob_single (hP : RowSum P) (u : S → ℝ) (a : A) :
    prob P E u [a] = ∑ i, u i * E i a := by
  simp [prob, step, act_one P hP]

theorem prob_cons (u : S → ℝ) (a : A) (w : List A) :
    prob P E u (a :: w) = prob P E (next P E u a) w := by
  simp only [prob, run_cons, step, act, next, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem prob_linear (u v : S → ℝ) (c d : ℝ) (w : List A) :
    prob P E (fun i => c * u i + d * v i) w =
      c * prob P E u w + d * prob P E v w := by
  simp only [prob, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end Words

-- A stationary reset chooses the destination independently of the source.
def mix {S : Type*} (β α : ℝ) (P : Kernel S) (π : S → ℝ) : Kernel S :=
  fun i j => β * P i j + α * π j

theorem mix_rows {S : Type*} [Fintype S] (β α : ℝ) (h : β + α = 1)
    (P : Kernel S) (π : S → ℝ) (hP : RowSum P) (hπ : Normalized π) :
    RowSum (mix β α P π) := by
  intro i
  simp only [mix, Finset.sum_add_distrib, ← Finset.mul_sum, hP i, hπ, mul_one]
  rw [show (∑ i, π i) = 1 from hπ, mul_one]
  exact h

theorem mix_stationary {S : Type*} [Fintype S] (β α : ℝ) (h : β + α = 1)
    (P : Kernel S) (π : S → ℝ) (hP : Stationary π P) (hπ : Normalized π) :
    Stationary π (mix β α P π) := by
  intro j
  calc
    ∑ i, π i * mix β α P π i j =
        ∑ i, (β * (π i * P i j) + (α * π j) * π i) := by
      apply Finset.sum_congr rfl; intro i _; unfold mix; ring
    _ = π j := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hP j, hπ, mul_one]
      calc β * π j + α * π j = (β + α) * π j := by ring
           _ = π j := by rw [h, one_mul]

section Reset
variable {S A : Type*} [Fintype S]
variable (β α : ℝ) (P : Kernel S) (E : Sensor S A) (π : S → ℝ)

theorem mix_next (hP : RowSum P) (u : S → ℝ) (a : A) :
    next (mix β α P π) E u a =
      fun j => β * next P E u a j + (α * prob P E u [a]) * π j := by
  funext j
  rw [prob_single P E hP]
  simp only [next, mix, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

-- Sum indexed by the first reset boundary. The remaining suffix is evaluated
-- with all reset choices included. Recursively expanding it gives exactly the
-- composition sum in the manuscript (one term per sequence of cut positions).
def cuts {A : Type*} (β α : ℝ) (f g : List A → ℝ) (p : List A) : List A → ℝ
  | [] => 0
  | a :: w => α * f p * g (a :: w) + β * cuts β α f g (p ++ [a]) w

theorem cuts_cons_prefix (f g : List A → ℝ) (a : A) (p w : List A) :
    cuts β α (fun q => f (a :: q)) g p w = cuts β α f g (a :: p) w := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih => simp only [cuts, ih, List.cons_append]

theorem first_cut (h : β + α = 1) (hP : RowSum P) (hπ : Normalized π)
    (u : S → ℝ) (a : A) (w : List A) :
    prob (mix β α P π) E u (a :: w) =
      β ^ w.length * prob P E u (a :: w) +
        cuts β α (prob P E u) (prob (mix β α P π) E π) [a] w := by
  induction w generalizing u a with
  | nil =>
    rw [prob_single (mix β α P π) E (mix_rows β α h P π hP hπ), prob_single P E hP]
    simp [cuts]
  | cons b w ih =>
    rw [prob_cons (mix β α P π) E u a, mix_next β α P E π hP, prob_linear]
    rw [ih (next P E u a) b]
    have hf : prob P E (next P E u a) = fun q => prob P E u (a :: q) := by
      funext q; exact (prob_cons P E u a q).symm
    rw [hf, cuts_cons_prefix]
    simp only [cuts, List.length_cons, pow_succ, List.cons_append, List.nil_append]
    ring

-- Only proper nonempty prefixes/suffixes enter the cut sum.
theorem cuts_congr_short (f g f' g' : List A → ℝ) (N : ℕ) (p w : List A)
    (hp : 0 < p.length) (hN : p.length + w.length ≤ N)
    (hf : ∀ q, q.length < N → f q = f' q)
    (hg : ∀ q, q.length < N → g q = g' q) :
    cuts β α f g p w = cuts β α f' g' p w := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    simp only [cuts]
    rw [hf p (by simp only [List.length_cons] at hN; omega),
      hg (a :: w) (by omega), ih (p ++ [a]) (by simp)
        (by simp only [List.length_append, List.length_cons, List.length_nil] at *; omega)]

end Reset

-- Comparing any two state spaces, reset preserves AND reflects equality of
-- their full observation laws. No reversibility premise is needed here.
theorem reset_preserves_reflects {S T A : Type*} [Fintype S] [Fintype T]
    (β α : ℝ) (hb : β ≠ 0) (h : β + α = 1)
    (P : Kernel S) (Q : Kernel T) (E : Sensor S A) (F : Sensor T A)
    (π : S → ℝ) (ρ : T → ℝ) (hP : RowSum P) (hQ : RowSum Q)
    (hπ : Normalized π) (hρ : Normalized ρ) :
    (∀ w, prob P E π w = prob Q F ρ w) ↔
    (∀ w, prob (mix β α P π) E π w = prob (mix β α Q ρ) F ρ w) := by
  constructor
  · intro hbase w
    generalize hn : w.length = n
    induction n using Nat.strong_induction_on generalizing w with
    | h n ih =>
      cases w with
      | nil => rw [prob_nil, prob_nil]; exact hπ.trans hρ.symm
      | cons a w =>
        rw [first_cut β α P E π h hP hπ, first_cut β α Q F ρ h hQ hρ,
          hbase (a :: w)]
        congr 1
        apply cuts_congr_short β α _ _ _ _ n [a] w (by simp)
          (by simp at hn ⊢; omega)
        · intro q _; exact hbase q
        · intro q hq; exact ih q.length hq q rfl
  · intro hmix w
    generalize hn : w.length = n
    induction n using Nat.strong_induction_on generalizing w with
    | h n ih =>
      cases w with
      | nil => rw [prob_nil, prob_nil]; exact hπ.trans hρ.symm
      | cons a w =>
        have hc := cuts_congr_short β α (prob P E π) (prob (mix β α P π) E π)
          (prob Q F ρ) (prob (mix β α Q ρ) F ρ) n [a] w (by simp)
          (by simp at hn ⊢; omega) (fun q hq => ih q.length hq q rfl) (fun q _ => hmix q)
        have hh := hmix (a :: w)
        rw [first_cut β α P E π h hP hπ, first_cut β α Q F ρ h hQ hρ, hc] at hh
        exact mul_left_cancel₀ (pow_ne_zero _ hb) (add_right_cancel hh)


section Adjoint
variable {S A : Type*} [Fintype S]

def WeightedAdjoint (π : S → ℝ) (P Q : Kernel S) : Prop :=
  ∀ i j, π i * P i j = π j * Q j i

def adj (π : S → ℝ) (P : Kernel S) : Kernel S := fun i j => π j * P j i / π i

theorem adj_weighted (π : S → ℝ) (P : Kernel S) (hπ : ∀ i, 0 < π i) :
    WeightedAdjoint π P (adj π P) := by
  intro i j
  unfold adj
  field_simp [ne_of_gt (hπ j)]

theorem adj_rows (π : S → ℝ) (P : Kernel S) (hπ : ∀ i, 0 < π i)
    (hs : Stationary π P) : RowSum (adj π P) := by
  intro i
  simp only [adj, div_eq_mul_inv, ← Finset.sum_mul, hs i, mul_inv_cancel₀ (ne_of_gt (hπ i))]

theorem adj_nonneg (π : S → ℝ) (P : Kernel S) (hπ : ∀ i, 0 < π i)
    (hP : ∀ i j, 0 ≤ P i j) : ∀ i j, 0 ≤ adj π P i j := by
  intro i j
  exact div_nonneg (mul_nonneg (hπ j).le (hP j i)) (hπ i).le

theorem weighted_stationary (π : S → ℝ) (P Q : Kernel S)
    (h : WeightedAdjoint π P Q) (hP : RowSum P) : Stationary π Q := by
  intro j
  calc
    ∑ i, π i * Q i j = ∑ i, π j * P j i := by
      apply Finset.sum_congr rfl; intro i _; exact (h j i).symm
    _ = π j := by rw [← Finset.mul_sum, hP j, mul_one]

theorem mass_act (π : S → ℝ) (P : Kernel S) (hs : Stationary π P) (v : S → ℝ) :
    (∑ i, π i * act P v i) = ∑ i, π i * v i := by
  simp only [act, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← hs j, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem weighted_next (π : S → ℝ) (P Q : Kernel S) (E : Sensor S A)
    (h : WeightedAdjoint π P Q) (f : S → ℝ) (a : A) :
    next P E (fun i => π i * f i) a = fun j => π j * act Q (fun i => E i a * f i) j := by
  funext j
  simp only [next, act, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  calc
    π i * f i * E i a * P i j = (π i * P i j) * (E i a * f i) := by ring
    _ = π j * (Q j i * (E i a * f i)) := by rw [h i j]; ring

theorem reverse_aux (π : S → ℝ) (P Q : Kernel S) (E : Sensor S A)
    (h : WeightedAdjoint π P Q) (w : List A) (v : S → ℝ) :
    prob P E (fun i => π i * act Q v i) w =
      ∑ i, π i * act Q (run Q E w.reverse v) i := by
  induction w generalizing v with
  | nil => simp
  | cons a w ih =>
    rw [prob_cons, weighted_next π P Q E h]
    change prob P E (fun i => π i * act Q (step Q E a v) i) w = _
    rw [ih, List.reverse_cons, run_append]
    rfl

theorem reverse_word (π : S → ℝ) (P Q : Kernel S) (E : Sensor S A)
    (h : WeightedAdjoint π P Q) (hP : RowSum P) (hQ : RowSum Q) (w : List A) :
    prob P E π w = prob Q E π w.reverse := by
  have hh := reverse_aux π P Q E h w (fun _ => 1)
  rw [act_one Q hQ] at hh
  simp only [mul_one] at hh
  rw [hh, mass_act π Q (weighted_stationary π P Q h hP)]
  rfl

-- A conjugate kernel is a relabeling by a permutation.
def conj (θ : S ≃ S) (P : Kernel S) : Kernel S := fun i j => P (θ i) (θ j)

theorem conj_rows (θ : S ≃ S) (P : Kernel S) (hP : RowSum P) : RowSum (conj θ P) := by
  intro i
  exact (θ.sum_comp (P (θ i))).trans (hP (θ i))

theorem run_conj (θ : S ≃ S) (P : Kernel S) (E : Sensor S A)
    (hE : ∀ i a, E (θ i) a = E i a) (w : List A) (i : S) :
    run (conj θ P) E w (fun _ => 1) i = run P E w (fun _ => 1) (θ i) := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    simp only [run_cons, step, act, conj, ih, hE]
    rw [θ.sum_comp (fun j => P (θ i) j * run P E w (fun _ => 1) j)]

theorem prob_conj (θ : S ≃ S) (P : Kernel S) (E : Sensor S A) (π : S → ℝ)
    (hE : ∀ i a, E (θ i) a = E i a) (hπ : ∀ i, π (θ i) = π i) (w : List A) :
    prob (conj θ P) E π w = prob P E π w := by
  simp only [prob, run_conj θ P E hE]
  exact Fintype.sum_equiv θ _ _ (fun i => by rw [hπ i])

def GeneralBalance (π : S → ℝ) (P : Kernel S) (θ : S ≃ S) : Prop :=
  ∀ i j, π i * P i j = π (θ j) * P (θ j) (θ i)

theorem even_balance_reversible (π : S → ℝ) (P : Kernel S) (E : Sensor S A) (θ : S ≃ S)
    (hP : RowSum P) (hθπ : ∀ i, π (θ i) = π i) (hE : ∀ i a, E (θ i) a = E i a)
    (hbal : GeneralBalance π P θ) : Reversible P E π := by
  have h : WeightedAdjoint π P (conj θ P) := by
    intro i j
    simpa only [conj, hθπ] using hbal i j
  intro w
  rw [reverse_word π P (conj θ P) E h hP (conj_rows θ P hP), prob_conj θ P E π hE hθπ]

end Adjoint

section Extraction
variable {S : Type*} [Fintype S]

def residual (α : ℝ) (P : Kernel S) (π : S → ℝ) : Kernel S :=
  fun i j => (P i j - α * π j) / (1 - α)

theorem exists_reset (P : Kernel S) (π : S → ℝ) (hP : ∀ i j, 0 < P i j)
    (hπ : ∀ i, 0 < π i) (hn : Normalized π) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ i j, α * π j < P i j := by
  classical
  have hne : Nonempty S := by
    by_contra h
    haveI : IsEmpty S := not_nonempty_iff.mp h
    simp [Normalized] at hn
  letI : Nonempty S := hne
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image (Finset.univ : Finset (S × S))
    (fun p => P p.1 p.2 / π p.2) Finset.univ_nonempty
  let m : ℝ := min 1 (P k.1 k.2 / π k.2)
  have hm : 0 < m := lt_min zero_lt_one (div_pos (hP _ _) (hπ _))
  refine ⟨m / 2, by linarith, ?_, ?_⟩
  · have hh : m ≤ 1 := min_le_left _ _
    linarith
  · intro i j
    apply (lt_div_iff₀ (hπ j)).mp
    have hmin : m ≤ P k.1 k.2 / π k.2 := min_le_right _ _
    have hh := hk (i,j) (Finset.mem_univ _)
    dsimp only at hh
    linarith

theorem residual_rows (α : ℝ) (P : Kernel S) (π : S → ℝ) (ha : α < 1)
    (hP : RowSum P) (hn : Normalized π) : RowSum (residual α P π) := by
  intro i
  simp only [residual, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hP i]
  rw [show (∑ j, π j) = 1 from hn, mul_one, mul_inv_cancel₀ (by linarith : 1 - α ≠ 0)]

theorem residual_stationary (α : ℝ) (P : Kernel S) (π : S → ℝ) (ha : α < 1)
    (hP : Stationary π P) (hn : Normalized π) : Stationary π (residual α P π) := by
  intro j
  calc
    ∑ i, π i * residual α P π i j =
      ∑ i, (π i * P i j - (α * π j) * π i) * (1 - α)⁻¹ := by
        apply Finset.sum_congr rfl; intro i _; unfold residual; rw [div_eq_mul_inv]; ring
    _ = π j := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hP j, hn, mul_one]
      field_simp [show 1 - α ≠ 0 by linarith]
      ring

theorem residual_pos (α : ℝ) (P : Kernel S) (π : S → ℝ) (ha : α < 1)
    (h : ∀ i j, α * π j < P i j) : ∀ i j, 0 < residual α P π i j := by
  intro i j
  exact div_pos (sub_pos.mpr (h i j)) (sub_pos.mpr ha)

theorem mix_residual (α : ℝ) (P : Kernel S) (π : S → ℝ) (ha : α < 1) :
    mix (1 - α) α (residual α P π) π = P := by
  funext i j
  unfold mix residual
  field_simp [show 1 - α ≠ 0 by linarith]

theorem mix_weighted (β α : ℝ) (P Q : Kernel S) (π : S → ℝ)
    (h : WeightedAdjoint π P Q) :
    WeightedAdjoint π (mix β α P π) (mix β α Q π) := by
  intro i j
  calc
    π i * mix β α P π i j = β * (π i * P i j) + α * (π i * π j) := by unfold mix; ring
    _ = π j * mix β α Q π j i := by rw [h i j]; unfold mix; ring

-- The key extraction result: reversibility of a reset mixture is equivalent
-- to reversibility of its residual, compared against the stationary adjoint.
theorem reset_reversible_iff {A : Type*} (β α : ℝ) (hb : β ≠ 0) (h : β + α = 1)
    (L : Kernel S) (E : Sensor S A) (π : S → ℝ) (hπ : ∀ i, 0 < π i)
    (hn : Normalized π) (hL : RowSum L) (hs : Stationary π L) :
    Reversible (mix β α L π) E π ↔ Reversible L E π := by
  let Q := adj π L
  have hQ : RowSum Q := adj_rows π L hπ hs
  have hW : WeightedAdjoint π L Q := adj_weighted π L hπ
  have hM := mix_weighted β α L Q π hW
  have rL (w : List A) := reverse_word π L Q E hW hL hQ w.reverse
  have rM (w : List A) := reverse_word π (mix β α L π) (mix β α Q π) E hM
      (mix_rows β α h L π hL hn) (mix_rows β α h Q π hQ hn) w.reverse
  have eL : Reversible L E π ↔ ∀ w, prob L E π w = prob Q E π w := by
    constructor
    · intro hr w; simpa using (hr w).trans (rL w)
    · intro he w; simpa using (he w).trans (by simpa using (rL w).symm)
  have eM : Reversible (mix β α L π) E π ↔
      ∀ w, prob (mix β α L π) E π w = prob (mix β α Q π) E π w := by
    constructor
    · intro hr w; simpa using (hr w).trans (rM w)
    · intro he w; simpa using (he w).trans (by simpa using (rM w).symm)
  exact eM.trans ((reset_preserves_reflects β α hb h L Q E E π π hL hQ hn hn).symm.trans eL.symm)

end Extraction

section Double
variable {S A : Type*} [Fintype S]

def copySwap (S : Type*) : S ⊕ S ≃ S ⊕ S := Equiv.sumComm S S

def liftπ (π : S → ℝ) : S ⊕ S → ℝ := Sum.elim (fun i => π i / 2) (fun i => π i / 2)
def liftE (E : Sensor S A) : Sensor (S ⊕ S) A := Sum.elim E E

def block (P Q : Kernel S) : Kernel (S ⊕ S)
  | .inl i, .inl j => P i j
  | .inr i, .inr j => Q i j
  | _, _ => 0

@[simp] theorem swap_left (i : S) : copySwap S (.inl i) = .inr i := rfl
@[simp] theorem swap_right (i : S) : copySwap S (.inr i) = .inl i := rfl

theorem copy_swap_involution (x : S ⊕ S) : copySwap S (copySwap S x) = x := by cases x <;> rfl

theorem copy_swap_no_fixed (x : S ⊕ S) : copySwap S x ≠ x := by cases x <;> simp

theorem double_card : Fintype.card (S ⊕ S) = 2 * Fintype.card S := by rw [Fintype.card_sum, two_mul]

theorem liftπ_normalized (π : S → ℝ) (hn : Normalized π) : Normalized (liftπ π) := by
  unfold Normalized
  rw [Fintype.sum_sum_type]
  simp only [liftπ, Sum.elim_inl, Sum.elim_inr, div_eq_mul_inv, ← Finset.sum_mul, hn]
  rw [show (∑ i, π i) = 1 from hn]
  norm_num

theorem liftπ_pos (π : S → ℝ) (hp : ∀ i, 0 < π i) : ∀ x, 0 < liftπ π x := by
  intro x; cases x with
  | inl i => exact div_pos (hp i) (by norm_num)
  | inr i => exact div_pos (hp i) (by norm_num)

theorem liftπ_even (π : S → ℝ) (x : S ⊕ S) : liftπ π (copySwap S x) = liftπ π x := by cases x <;> rfl

theorem liftE_even (E : Sensor S A) (x : S ⊕ S) (a : A) : liftE E (copySwap S x) a = liftE E x a := by cases x <;> rfl

theorem liftE_ok [Fintype A] (E : Sensor S A) (he : SensorOK E) : SensorOK (liftE E) := by
  constructor
  · intro x a; cases x with
    | inl i => exact he.1 i a
    | inr i => exact he.1 i a
  · intro x; cases x with
    | inl i => exact he.2 i
    | inr i => exact he.2 i

theorem liftE_range (E : Sensor S A) : Set.range (liftE E) = Set.range E := by
  ext v; constructor
  · rintro ⟨x, rfl⟩
    cases x with
    | inl i => exact ⟨i, rfl⟩
    | inr i => exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩

-- Real matrix row rank, i.e. dimension of the linear span of its sensor rows.
def emissionRank (E : Sensor S A) : ℕ := Module.finrank ℝ (Submodule.span ℝ (Set.range E))

theorem liftE_rank (E : Sensor S A) : emissionRank (liftE E) = emissionRank E := by
  unfold emissionRank
  rw [liftE_range]

-- Also use the image-space definition in Mathlib.Data.Matrix.Rank, without
-- importing that uncached module: Matrix.rank E is defined as this finrank.
def matrixImageRank [Fintype A] (E : Sensor S A) : ℕ :=
  Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (E : Matrix S A ℝ)))

theorem liftE_image_rank [Fintype A] (E : Sensor S A) :
    matrixImageRank (liftE E) = matrixImageRank E := by
  let dup : (S → ℝ) →ₗ[ℝ] (S ⊕ S → ℝ) := LinearMap.funLeft ℝ ℝ (Sum.elim id id)
  have hi : Function.Injective dup := by
    intro u v h
    funext i
    exact congrFun h (.inl i)
  have hcomp : Matrix.mulVecLin (liftE E : Matrix (S ⊕ S) A ℝ) =
      dup.comp (Matrix.mulVecLin (E : Matrix S A ℝ)) := by
    apply LinearMap.ext
    intro v
    funext x
    cases x <;> rfl
  unfold matrixImageRank
  rw [hcomp, LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective dup hi (LinearMap.range (Matrix.mulVecLin E))).finrank_eq.symm

theorem block_rows (P Q : Kernel S) (hP : RowSum P) (hQ : RowSum Q) : RowSum (block P Q) := by
  intro x; cases x with
  | inl i => simpa [Fintype.sum_sum_type, block] using hP i
  | inr i => simpa [Fintype.sum_sum_type, block] using hQ i

theorem block_nonneg (P Q : Kernel S) (hP : ∀ i j, 0 ≤ P i j) (hQ : ∀ i j, 0 ≤ Q i j) :
    ∀ x y, 0 ≤ block P Q x y := by
  intro x y; cases x <;> cases y <;> simp [block, hP, hQ]

theorem block_stationary (P Q : Kernel S) (π : S → ℝ) (hP : Stationary π P) (hQ : Stationary π Q) :
    Stationary (liftπ π) (block P Q) := by
  intro x; cases x with
  | inl j =>
    rw [Fintype.sum_sum_type]
    simp only [liftπ, Sum.elim_inl, Sum.elim_inr, block, mul_zero, Finset.sum_const_zero, add_zero]
    calc
      ∑ i, π i / 2 * P i j = (∑ i, π i * P i j) / 2 := by
        simp only [div_eq_mul_inv, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
      _ = π j / 2 := by rw [hP j]
  | inr j =>
    rw [Fintype.sum_sum_type]
    simp only [liftπ, Sum.elim_inl, Sum.elim_inr, block, mul_zero, Finset.sum_const_zero, zero_add]
    calc
      ∑ i, π i / 2 * Q i j = (∑ i, π i * Q i j) / 2 := by
        simp only [div_eq_mul_inv, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
      _ = π j / 2 := by rw [hQ j]

theorem block_balance (P Q : Kernel S) (π : S → ℝ) (h : WeightedAdjoint π P Q) :
    GeneralBalance (liftπ π) (block P Q) (copySwap S) := by
  intro x y
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      change π i / 2 * P i j = π j / 2 * Q j i
      linarith [h i j]
    | inr j => simp [block]
  | inr i =>
    cases y with
    | inl j => simp [block]
    | inr j =>
      change π i / 2 * Q i j = π j / 2 * P j i
      linarith [h j i]

theorem mix_balance {T : Type*} (β α : ℝ) (P : Kernel T) (π : T → ℝ) (θ : T ≃ T)
    (he : ∀ i, π (θ i) = π i) (h : GeneralBalance π P θ) : GeneralBalance π (mix β α P π) θ := by
  intro i j
  calc
    π i * mix β α P π i j = β * (π i * P i j) + α * (π i * π j) := by unfold mix; ring
    _ = π (θ j) * mix β α P π (θ j) (θ i) := by rw [h i j]; unfold mix; rw [he i, he j]; ring

theorem block_run_left (P Q : Kernel S) (E : Sensor S A) (w : List A) (i : S) :
    run (block P Q) (liftE E) w (fun _ => 1) (.inl i) = run P E w (fun _ => 1) i := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    simp only [run_cons, step, act, Fintype.sum_sum_type, block, zero_mul, Finset.sum_const_zero, add_zero, zero_add, ih]
    rfl

theorem block_run_right (P Q : Kernel S) (E : Sensor S A) (w : List A) (i : S) :
    run (block P Q) (liftE E) w (fun _ => 1) (.inr i) = run Q E w (fun _ => 1) i := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    simp only [run_cons, step, act, Fintype.sum_sum_type, block, zero_mul, Finset.sum_const_zero, add_zero, zero_add, ih]
    rfl

theorem block_word (P Q : Kernel S) (E : Sensor S A) (π : S → ℝ) (w : List A) :
    prob (block P Q) (liftE E) (liftπ π) w = (prob P E π w + prob Q E π w) / 2 := by
  simp only [prob, Fintype.sum_sum_type, liftπ, Sum.elim_inl, Sum.elim_inr, block_run_left, block_run_right]
  rw [add_div]
  congr 1 <;> simp only [div_eq_mul_inv, Finset.sum_mul] <;>
    apply Finset.sum_congr rfl <;> intro i _ <;> ring

end Double


section Cylinders
variable {S T A : Type*} [Fintype S] [Fintype T] [Fintype A]

-- none means an unobserved clock tick, not an extra sensor symbol.
def wild (E : Sensor S A) (i : S) : Option A → ℝ
  | none => 1
  | some a => E i a

-- Marginalize missing ticks by summing over all possible symbols.
def marginal (f : List A → ℝ) : List (Option A) → ℝ
  | [] => f []
  | some a :: w => marginal (fun z => f (a :: z)) w
  | none :: w => ∑ a : A, marginal (fun z => f (a :: z)) w

theorem wild_none_sum (P : Kernel S) (E : Sensor S A) (he : SensorOK E)
    (u : S → ℝ) (w : List (Option A)) :
    prob P (wild E) u (none :: w) = ∑ a : A, prob P (wild E) u (some a :: w) := by
  simp only [prob, run_cons, step, wild, one_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum, ← Finset.sum_mul, he.2 i, one_mul]

theorem marginal_correct (P : Kernel S) (E : Sensor S A) (he : SensorOK E)
    (u : S → ℝ) (w : List (Option A)) :
    marginal (prob P E u) w = prob P (wild E) u w := by
  induction w generalizing u with
  | nil => simp [marginal]
  | cons a w ih =>
    cases a with
    | some a =>
      simp only [marginal]
      have hf : (fun z => prob P E u (a :: z)) = prob P E (next P E u a) := by
        funext z; exact prob_cons P E u a z
      rw [hf, ih, prob_cons]
      rfl
    | none =>
      rw [wild_none_sum P E he]
      simp only [marginal]
      apply Finset.sum_congr rfl
      intro a _
      have hf : (fun z => prob P E u (a :: z)) = prob P E (next P E u a) := by
        funext z; exact prob_cons P E u a z
      rw [hf, ih, prob_cons]
      rfl

theorem selected_cylinder_equality (P : Kernel S) (Q : Kernel T) (E : Sensor S A)
    (F : Sensor T A) (π : S → ℝ) (ρ : T → ℝ) (he : SensorOK E) (hf : SensorOK F)
    (h : ∀ w, prob P E π w = prob Q F ρ w) (w : List (Option A)) :
    prob P (wild E) π w = prob Q (wild F) ρ w := by
  rw [← marginal_correct P E he, ← marginal_correct Q F hf, funext h]

-- Equality of the entire word Hankel matrix, not just its finite truncations.
theorem word_hankel_equality (P : Kernel S) (Q : Kernel T) (E : Sensor S A)
    (F : Sensor T A) (π : S → ℝ) (ρ : T → ℝ)
    (h : ∀ w, prob P E π w = prob Q F ρ w) :
    (fun u v : List A => prob P E π (u ++ v)) = (fun u v : List A => prob Q F ρ (u ++ v)) := by
  funext u v; exact h (u ++ v)

end Cylinders

section Consequences
variable {S : Type*} [Fintype S]

def OrdinaryBalance (π : S → ℝ) (P : Kernel S) : Prop := WeightedAdjoint π P P

theorem mix_ordinary_iff (β α : ℝ) (P : Kernel S) (π : S → ℝ) (hb : β ≠ 0) :
    OrdinaryBalance π (mix β α P π) ↔ OrdinaryBalance π P := by
  constructor
  · intro h i j
    have hh := h i j
    unfold mix at hh
    apply mul_left_cancel₀ hb
    linarith only [hh]
  · intro h
    exact mix_weighted β α P P π h

theorem block_ordinary_iff (P Q : Kernel S) (π : S → ℝ) (hw : WeightedAdjoint π P Q) :
    OrdinaryBalance (liftπ π) (block P Q) ↔ OrdinaryBalance π P := by
  constructor
  · intro h i j
    have hh := h (.inl i) (.inl j)
    change π i / 2 * P i j = π j / 2 * P j i at hh
    linarith
  · intro h x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        change π i / 2 * P i j = π j / 2 * P j i
        linarith [h i j]
      | inr j => simp [block]
    | inr i =>
      cases y with
      | inl j => simp [block]
      | inr j =>
        change π i / 2 * Q i j = π j / 2 * Q j i
        linarith [hw i j, hw j i, h i j]

-- Uniform total variation bound between any two reset-mixture rows.
theorem mix_row_tv_bound (β α : ℝ) (P : Kernel S) (π : S → ℝ)
    (hb : 0 ≤ β) (hP : RowSum P) (hp : ∀ i j, 0 ≤ P i j) (x z : S) :
    (∑ y, |mix β α P π x y - mix β α P π z y|) / 2 ≤ β := by
  have hterm (y : S) : |mix β α P π x y - mix β α P π z y| ≤ β * (P x y + P z y) := by
    have hd : mix β α P π x y - mix β α P π z y = β * (P x y - P z y) := by unfold mix; ring
    rw [hd, abs_mul, abs_of_nonneg hb]
    apply mul_le_mul_of_nonneg_left _ hb
    exact abs_le.mpr ⟨by linarith [hp x y], by linarith [hp z y]⟩
  have hh := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => hterm y)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hP x, hP z] at hh
  linarith

end Consequences

section Main
variable {S A : Type*} [Fintype S] [Fintype A]

-- If the stationary probability is only given as nonnegative, strict
-- positivity of all transition entries already forces full support.
theorem stationary_positive_of_positive (P : Kernel S) (π : S → ℝ)
    (hP : ∀ i j, 0 < P i j) (hπ : ∀ i, 0 ≤ π i)
    (hn : Normalized π) (hs : Stationary π P) : ∀ j, 0 < π j := by
  classical
  have hsome : ∃ i, 0 < π i := by
    by_contra h
    push_neg at h
    have hz : ∀ i, π i = 0 := fun i => le_antisymm (h i) (hπ i)
    unfold Normalized at hn
    simp [hz] at hn
  obtain ⟨i, hi⟩ := hsome
  intro j
  calc
    0 < π i * P i j := mul_pos hi (hP i j)
    _ ≤ ∑ k, π k * P k j := Finset.single_le_sum (fun k _ => mul_nonneg (hπ k) (hP k j).le) (Finset.mem_univ i)
    _ = π j := hs j

-- Explicit construction, not merely existential matching of word probabilities.
def dilationKernel (α : ℝ) (P : Kernel S) (π : S → ℝ) : Kernel (S ⊕ S) :=
  let L := residual α P π
  mix (1 - α) α (block L (adj π L)) (liftπ π)

-- The finite HMM hypotheses are exactly the positivity/normalization,
-- stationarity, passive sensor and full observed reversibility in Theorem 5.
-- The state type S ⊕ S represents two disjoint copies of every original state.
theorem positive_parity_dilation (P : Kernel S) (π : S → ℝ) (E : Sensor S A)
    (hP : ∀ i j, 0 < P i j) (hrows : RowSum P) (hπ : ∀ i, 0 < π i)
    (hn : Normalized π) (hs : Stationary π P) (he : SensorOK E)
    (hr : Reversible P E π) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ (∀ i j, α * π j < P i j) ∧
      RowSum (dilationKernel α P π) ∧
      (∀ x y, 0 < dilationKernel α P π x y) ∧
      Stationary (liftπ π) (dilationKernel α P π) ∧
      Normalized (liftπ π) ∧ (∀ x, 0 < liftπ π x) ∧
      SensorOK (liftE E) ∧
      (∀ i, liftπ π (.inl i) = π i / 2 ∧ liftπ π (.inr i) = π i / 2) ∧
      (∀ i a, liftE E (.inl i) a = E i a ∧ liftE E (.inr i) a = E i a) ∧
      Fintype.card (S ⊕ S) = 2 * Fintype.card S ∧
      (∀ i : S, copySwap S (.inl i) = .inr i ∧ copySwap S (.inr i) = .inl i) ∧
      (∀ x, copySwap S (copySwap S x) = x ∧ copySwap S x ≠ x) ∧
      (∀ x, liftπ π (copySwap S x) = liftπ π x) ∧
      (∀ x a, liftE E (copySwap S x) a = liftE E x a) ∧
      GeneralBalance (liftπ π) (dilationKernel α P π) (copySwap S) ∧
      emissionRank (liftE E) = emissionRank E ∧
      matrixImageRank (liftE E) = matrixImageRank E ∧
      (∀ w, prob (dilationKernel α P π) (liftE E) (liftπ π) w = prob P E π w) := by
  obtain ⟨α, ha, ha1, hbound⟩ := exists_reset P π hP hπ hn
  let L := residual α P π
  let Q := adj π L
  let K := block L Q
  let β := 1 - α
  have hb : 0 < β := sub_pos.mpr ha1
  have hsum : β + α = 1 := by dsimp [β]; ring
  have hdec : mix β α L π = P := mix_residual α P π ha1
  have hL : RowSum L := residual_rows α P π ha1 hrows hn
  have hsL : Stationary π L := residual_stationary α P π ha1 hs hn
  have hpL : ∀ i j, 0 ≤ L i j := fun i j => (residual_pos α P π ha1 hbound i j).le
  have hQ : RowSum Q := adj_rows π L hπ hsL
  have hw : WeightedAdjoint π L Q := adj_weighted π L hπ
  have hsQ : Stationary π Q := weighted_stationary π L Q hw hL
  have hpQ : ∀ i j, 0 ≤ Q i j := adj_nonneg π L hπ hpL
  have hK : RowSum K := block_rows L Q hL hQ
  have hsK : Stationary (liftπ π) K := block_stationary L Q π hsL hsQ
  have hpK : ∀ x y, 0 ≤ K x y := block_nonneg L Q hpL hpQ
  have hn' := liftπ_normalized π hn
  have hp' := liftπ_pos π hπ
  have hrL : Reversible L E π := by
    apply (reset_reversible_iff β α hb.ne' hsum L E π hπ hn hL hsL).mp
    rw [hdec]; exact hr
  have heq (w : List A) : prob L E π w = prob Q E π w := by
    calc
      prob L E π w = prob L E π w.reverse := hrL w
      _ = prob Q E π w := by simpa using reverse_word π L Q E hw hL hQ w.reverse
  have hKlaw (w : List A) : prob K (liftE E) (liftπ π) w = prob L E π w := by
    change prob (block L Q) (liftE E) (liftπ π) w = _
    rw [block_word, ← heq]; ring
  have hfull := (reset_preserves_reflects β α hb.ne' hsum K L (liftE E) E
    (liftπ π) π hK hL hn' hn).mp hKlaw
  have hbal : GeneralBalance (liftπ π) K (copySwap S) := block_balance L Q π hw
  refine ⟨α, ha, ha1, hbound, ?_, ?_, ?_, hn', hp', liftE_ok E he, ?_, ?_, double_card,
    ?_, ?_, liftπ_even π, liftE_even E, ?_, liftE_rank E, liftE_image_rank E, ?_⟩
  · exact mix_rows β α hsum K (liftπ π) hK hn'
  · intro x y
    change 0 < β * K x y + α * liftπ π y
    exact add_pos_of_nonneg_of_pos (mul_nonneg hb.le (hpK x y)) (mul_pos ha (hp' y))
  · exact mix_stationary β α hsum K (liftπ π) hsK hn'
  · intro i; exact ⟨rfl, rfl⟩
  · intro i a; exact ⟨rfl, rfl⟩
  · intro i; exact ⟨rfl, rfl⟩
  · intro x; exact ⟨copy_swap_involution x, copy_swap_no_fixed x⟩
  · exact mix_balance β α K (liftπ π) (copySwap S) (liftπ_even π) hbal
  · intro w
    change prob (mix β α K (liftπ π)) (liftE E) (liftπ π) w = prob P E π w
    rw [hfull w, hdec]

end Main

-- Further consequences of the very same explicit construction.
theorem dilation_ordinary_iff {S : Type*} [Fintype S] (P : Kernel S) (π : S → ℝ)
    (α : ℝ) (ha : α < 1) (hπ : ∀ i, 0 < π i) :
    OrdinaryBalance (liftπ π) (dilationKernel α P π) ↔ OrdinaryBalance π P := by
  let L := residual α P π
  let Q := adj π L
  have hb : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt ha)
  unfold dilationKernel
  change OrdinaryBalance (liftπ π) (mix (1 - α) α (block L Q) (liftπ π)) ↔ _
  rw [mix_ordinary_iff _ _ _ _ hb, block_ordinary_iff L Q π (adj_weighted π L hπ),
    ← mix_ordinary_iff (1 - α) α L π hb, mix_residual α P π ha]

theorem dilation_tv_bound {S : Type*} [Fintype S] (P : Kernel S) (π : S → ℝ)
    (α : ℝ) (ha : α < 1) (hπ : ∀ i, 0 < π i) (hn : Normalized π)
    (hr : RowSum P) (hs : Stationary π P) (hbound : ∀ i j, α * π j < P i j)
    (x z : S ⊕ S) :
    (∑ y, |dilationKernel α P π x y - dilationKernel α P π z y|) / 2 ≤ 1 - α := by
  let L := residual α P π
  have hL := residual_rows α P π ha hr hn
  have hsL := residual_stationary α P π ha hs hn
  have hpL : ∀ i j, 0 ≤ L i j := fun i j => (residual_pos α P π ha hbound i j).le
  exact mix_row_tv_bound (1 - α) α (block L (adj π L)) (liftπ π) (sub_nonneg.mpr ha.le)
    (block_rows L (adj π L) hL (adj_rows π L hπ hsL))
    (block_nonneg L (adj π L) hpL (adj_nonneg π L hπ hpL)) x z

#print axioms first_cut
#print axioms reset_preserves_reflects
#print axioms reverse_word
#print axioms even_balance_reversible
#print axioms exists_reset
#print axioms reset_reversible_iff
#print axioms block_balance
#print axioms block_word
#print axioms liftE_rank
#print axioms liftE_image_rank
#print axioms stationary_positive_of_positive
#print axioms positive_parity_dilation
#check positive_parity_dilation
#check even_balance_reversible
#print axioms selected_cylinder_equality
#print axioms word_hankel_equality
#print axioms dilation_ordinary_iff
#print axioms dilation_tv_bound

end LF03
