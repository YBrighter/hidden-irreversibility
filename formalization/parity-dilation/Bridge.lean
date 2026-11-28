import LF03
import Resources

/-! Connection of the exact-equilibrium reflection matrices to stationary
passive HMM conditional half-probes on a common finite unit-clock window.
The midpoint is excluded from the half-word; each conditional law starts
with a transition. Missing readings can be ignored by a probe function. -/
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace LF03.Bridge

variable {S A I J : Type*} [Fintype S] [Fintype A] [Fintype I] [Fintype J]

theorem adj_conj (π : S → ℝ) (P : Kernel S) (θ : S ≃ S)
    (hp : ∀ x, 0 < π x) (hθπ : ∀ x, π (θ x) = π x)
    (hbal : GeneralBalance π P θ) : adj π P = conj θ P := by
  funext i j
  have hw := hbal j i
  rw [hθπ] at hw
  change π j * P j i / π i = P (θ i) (θ j)
  exact (div_eq_iff (hp i).ne').mpr (by linarith)

def halfProb (P : Kernel S) (E : Sensor S A) (w : List A) (x : S) : ℝ :=
  act P (run P E w (fun _ => 1)) x

theorem halfProb_conj (θ : S ≃ S) (P : Kernel S) (E : Sensor S A)
    (he : ∀ x a, E (θ x) a = E x a) (w : List A) (x : S) :
    halfProb (conj θ P) E w x = halfProb P E w (θ x) := by
  simp only [halfProb, act, conj, run_conj θ P E he]
  exact θ.sum_comp (fun j => P (θ x) j * run P E w (fun _ => 1) j)

-- Push an arbitrary prefix through a weighted adjoint. This is a finite
-- algebraic statement about the same List word law used in Theorem 5.
theorem prefix_weighted (π : S → ℝ) (P Q : Kernel S) (E : Sensor S A)
    (h : WeightedAdjoint π P Q) (p z : List A) (v : S → ℝ) :
    prob P E (fun i => π i * act Q v i) (p ++ z) =
      prob P E (fun i => π i * act Q (run Q E p.reverse v) i) z := by
  induction p generalizing v with
  | nil => rfl
  | cons a p ih =>
    simp only [List.cons_append]
    rw [prob_cons, weighted_next π P Q E h]
    change prob P E (fun i => π i * act Q (step Q E a v) i) (p ++ z) = _
    rw [ih, List.reverse_cons, run_append]
    rfl

theorem midpoint_joint (π : S → ℝ) (P Q : Kernel S) (E : Sensor S A)
    (h : WeightedAdjoint π P Q) (hQ : RowSum Q) (past future : List A) (a : A) :
    prob P E π (past.reverse ++ a :: future) =
      ∑ x, π x * halfProb Q E past x * E x a * halfProb P E future x := by
  have hh := prefix_weighted π P Q E h past.reverse (a :: future) (fun _ => 1)
  rw [act_one Q hQ] at hh
  simp only [mul_one, List.reverse_reverse] at hh
  rw [hh]
  simp only [prob, run_cons, step, halfProb]
  apply Finset.sum_congr rfl; intro x _; ring

-- All words of k readings are enumerated by Fin k → A.
-- g is an arbitrary real probe (bounded probes are a special case).
def meanProbe (P : Kernel S) (E : Sensor S A) (k : ℕ)
    (g : I → (Fin k → A) → ℝ) : Matrix S I ℝ :=
  fun x i => ∑ w : Fin k → A, g i w * halfProb P E (List.ofFn w) x

def midMean (E : Sensor S A) (h : A → ℝ) : S → ℝ := fun x => ∑ a, E x a * h a

theorem mid_even (E : Sensor S A) (θ : S ≃ S) (he : ∀ x a, E (θ x) a = E x a)
    (h : A → ℝ) : ∀ x, midMean E h (θ x) = midMean E h x := by
  intro x
  simp [midMean, he]

theorem past_probe_eq (π : S → ℝ) (P : Kernel S) (E : Sensor S A) (θ : S ≃ S)
    (hp : ∀ x, 0 < π x) (hθπ : ∀ x, π (θ x) = π x) (hE : ∀ x a, E (θ x) a = E x a)
    (hbal : GeneralBalance π P θ) (k : ℕ) (g : I → (Fin k → A) → ℝ) (x : S) (i : I) :
    meanProbe (adj π P) E k g x i = meanProbe P E k g (θ x) i := by
  rw [adj_conj π P θ hp hθπ hbal]
  simp [meanProbe, halfProb_conj θ P E hE]

-- Conditional independence of outward past/future and midpoint given X₀
-- gives these finite sums: sum π(x) times the three conditional means.
-- The past conditional kernel is the ordinary stationary adjoint.
def rawCross (π : S → ℝ) (P : Kernel S) (E : Sensor S A) (k : ℕ)
    (g : I → (Fin k → A) → ℝ) (g' : J → (Fin k → A) → ℝ) (d : S → ℝ) : Matrix I J ℝ :=
  fun i j => ∑ x, π x * meanProbe (adj π P) E k g x i * d x * meanProbe P E k g' x j

-- Direct expectation over complete observed words. The order of the first
-- half is reversed because the past probe is read outward from X₀.
def observedCross (π : S → ℝ) (P : Kernel S) (E : Sensor S A) (k : ℕ)
    (g : I → (Fin k → A) → ℝ) (g' : J → (Fin k → A) → ℝ) (h : A → ℝ) : Matrix I J ℝ :=
  fun i j => ∑ w : Fin k → A, ∑ z : Fin k → A, ∑ a : A,
    g i w * g' j z * h a * prob P E π ((List.ofFn w).reverse ++ a :: List.ofFn z)

theorem observedCross_factor (π : S → ℝ) (P : Kernel S) (E : Sensor S A)
    (hp : ∀ x, 0 < π x) (hs : Stationary π P) (k : ℕ)
    (g : I → (Fin k → A) → ℝ) (g' : J → (Fin k → A) → ℝ) (h : A → ℝ) :
    observedCross π P E k g g' h = rawCross π P E k g g' (midMean E h) := by
  funext i j
  simp only [observedCross, midpoint_joint π P (adj π P) E (adj_weighted π P hp) (adj_rows π P hp hs), Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset S)),
    Finset.sum_comm (s := (Finset.univ : Finset (Fin k → A))) (t := (Finset.univ : Finset S))]
  simp only [rawCross, meanProbe, midMean, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro z _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro w _
  ring

-- Exact reflection representation of raw cross moments (with or without
-- the signed midpoint). This applies to two different probe families too.
theorem equilibrium_raw_cross (π : S → ℝ) (P : Kernel S) (E : Sensor S A) (θ : S ≃ S)
    (hθ : ∀ x, θ (θ x) = x) (hp : ∀ x, 0 < π x) (hθπ : ∀ x, π (θ x) = π x)
    (hE : ∀ x a, E (θ x) a = E x a) (hbal : GeneralBalance π P θ)
    (k : ℕ) (g : I → (Fin k → A) → ℝ) (g' : J → (Fin k → A) → ℝ)
    (d : S → ℝ) (_hd : ∀ x, d (θ x) = d x) :
    rawCross π P E k g g' d = Resources.crossGram π θ (meanProbe P E k g) (Resources.center d (meanProbe P E k g')) := by
  funext i j
  simp only [rawCross, past_probe_eq π P E θ hp hθπ hE hbal, Resources.crossGram, Resources.refl, Resources.center]
  apply Fintype.sum_equiv θ
  intro x
  rw [hθπ, hθ]
  ring

def rawC (π : S → ℝ) (P : Kernel S) (E : Sensor S A) (k : ℕ)
    (g : I → (Fin k → A) → ℝ) : Matrix I I ℝ := rawCross π P E k g g (fun _ => 1)

def rawJ (π : S → ℝ) (P : Kernel S) (E : Sensor S A) (k : ℕ)
    (g : I → (Fin k → A) → ℝ) (h : A → ℝ) : Matrix I I ℝ := rawCross π P E k g g (midMean E h)

theorem equilibrium_C (π : S → ℝ) (P : Kernel S) (E : Sensor S A) (θ : S ≃ S)
    (hθ : ∀ x, θ (θ x) = x) (hp : ∀ x, 0 < π x) (hθπ : ∀ x, π (θ x) = π x)
    (hE : ∀ x a, E (θ x) a = E x a) (hbal : GeneralBalance π P θ)
    (k : ℕ) (g : I → (Fin k → A) → ℝ) :
    rawC π P E k g = Resources.C π θ (meanProbe P E k g) := by
  unfold rawC
  rw [equilibrium_raw_cross π P E θ hθ hp hθπ hE hbal k g g (fun _ => 1) (fun _ => rfl)]
  funext i j
  simp [Resources.C, Resources.crossGram, Resources.center]

theorem equilibrium_J (π : S → ℝ) (P : Kernel S) (E : Sensor S A) (θ : S ≃ S)
    (hθ : ∀ x, θ (θ x) = x) (hp : ∀ x, 0 < π x) (hθπ : ∀ x, π (θ x) = π x)
    (hE : ∀ x a, E (θ x) a = E x a) (hbal : GeneralBalance π P θ)
    (k : ℕ) (g : I → (Fin k → A) → ℝ) (h : A → ℝ) :
    rawJ π P E k g h = Resources.pencilJ π θ (midMean E h) (meanProbe P E k g) :=
  equilibrium_raw_cross π P E θ hθ hp hθπ hE hbal k g g (midMean E h) (mid_even E θ hE h)

-- The two matrices above are already symmetric in exact equilibrium, so
-- they coincide with the symmetrized observable matrices in Theorem 2.
theorem equilibrium_C_symmetric (π : S → ℝ) (θ : S ≃ S) (hθ : ∀ x, θ (θ x) = x)
    (he : ∀ x, π (θ x) = π x) (F : Matrix S I ℝ) (i j : I) :
    Resources.C π θ F i j = Resources.C π θ F j i :=
  Resources.refl_symm π θ hθ he (fun x => F x i) (fun x => F x j)

theorem equilibrium_J_symmetric (π : S → ℝ) (θ : S ≃ S) (hθ : ∀ x, θ (θ x) = x)
    (he : ∀ x, π (θ x) = π x) (F : Matrix S I ℝ) (d : S → ℝ) (hd : ∀ x, d (θ x) = d x) (i j : I) :
    Resources.pencilJ π θ d F i j = Resources.pencilJ π θ d F j i := by
  simp only [Resources.pencilJ, Resources.crossGram, Resources.center, Resources.refl]
  apply Fintype.sum_equiv θ
  intro x
  rw [he, hθ, ← hd x]
  ring

-- The actual conditional-mean HMM version of the equilibrium parity bound.
theorem hmm_parity_lower_bound [LinearOrder S] (π : S → ℝ) (P : Kernel S) (E : Sensor S A) (θ : S ≃ S)
    (hθ : ∀ x, θ (θ x) = x) (hp : ∀ x, 0 < π x) (hθπ : ∀ x, π (θ x) = π x)
    (hE : ∀ x a, E (θ x) a = E x a) (hbal : GeneralBalance π P θ)
    (k : ℕ) (g : I → (Fin k → A) → ℝ) (h : A → ℝ)
    (hC : rawC π P E k g = 0) (hJ : Function.Injective (rawJ π P E k g h).mulVecLin) :
    Fintype.card I ≤ Resources.pairCount θ := by
  rw [equilibrium_C π P E θ hθ hp hθπ hE hbal] at hC
  rw [equilibrium_J π P E θ hθ hp hθπ hE hbal] at hJ
  exact Resources.parity_lower_bound π θ hθ hp (midMean E h) (meanProbe P E k g) hC hJ

theorem hmm_state_lower_bound [LinearOrder S] (π : S → ℝ) (P : Kernel S) (E : Sensor S A) (θ : S ≃ S)
    (hθ : ∀ x, θ (θ x) = x) (hp : ∀ x, 0 < π x) (hθπ : ∀ x, π (θ x) = π x)
    (hE : ∀ x a, E (θ x) a = E x a) (hbal : GeneralBalance π P θ)
    (k : ℕ) (g : I → (Fin k → A) → ℝ) (g' : J → (Fin k → A) → ℝ) (h : A → ℝ)
    (hC : rawC π P E k g = 0) (hJ : Function.Injective (rawJ π P E k g h).mulVecLin)
    (hG : Resources.PosDefGram (rawC π P E k g')) (horth : rawCross π P E k g g' (fun _ => 1) = 0) :
    2 * Fintype.card I + Fintype.card J ≤ Fintype.card S := by
  rw [equilibrium_C π P E θ hθ hp hθπ hE hbal] at hC hG
  rw [equilibrium_J π P E θ hθ hp hθπ hE hbal] at hJ
  rw [equilibrium_raw_cross π P E θ hθ hp hθπ hE hbal k g g' (fun _ => 1) (fun _ => rfl)] at horth
  have hcen : Resources.center (fun _ : S => 1) (meanProbe P E k g') = meanProbe P E k g' := by
    funext i j; simp [Resources.center]
  rw [hcen] at horth
  exact Resources.state_lower_bound π θ hθ hθπ hp (midMean E h) (meanProbe P E k g) (meanProbe P E k g') hC hJ hG horth

-- Express the resource conclusion directly in terms of complete observation
-- words, rather than assuming the factorized reflection representation.
theorem observedCross_no_center (π : S → ℝ) (P : Kernel S) (E : Sensor S A)
    (hp : ∀ x, 0 < π x) (hs : Stationary π P) (he : SensorOK E) (k : ℕ)
    (g : I → (Fin k → A) → ℝ) (g' : J → (Fin k → A) → ℝ) :
    observedCross π P E k g g' (fun _ => 1) = rawCross π P E k g g' (fun _ => 1) := by
  rw [observedCross_factor π P E hp hs]
  have hmid : midMean E (fun _ => 1) = fun _ => 1 := by
    funext x
    simpa [midMean] using he.2 x
  rw [hmid]

theorem observed_parity_lower_bound [LinearOrder S] (π : S → ℝ) (P : Kernel S) (E : Sensor S A) (θ : S ≃ S)
    (hθ : ∀ x, θ (θ x) = x) (hp : ∀ x, 0 < π x) (hs : Stationary π P) (he : SensorOK E)
    (hθπ : ∀ x, π (θ x) = π x) (hE : ∀ x a, E (θ x) a = E x a) (hbal : GeneralBalance π P θ)
    (k : ℕ) (g : I → (Fin k → A) → ℝ) (h : A → ℝ)
    (hC : observedCross π P E k g g (fun _ => 1) = 0)
    (hJ : Function.Injective (observedCross π P E k g g h).mulVecLin) :
    Fintype.card I ≤ Resources.pairCount θ := by
  rw [observedCross_no_center π P E hp hs he] at hC
  rw [observedCross_factor π P E hp hs] at hJ
  exact hmm_parity_lower_bound π P E θ hθ hp hθπ hE hbal k g h hC hJ

theorem observed_state_lower_bound [LinearOrder S] (π : S → ℝ) (P : Kernel S) (E : Sensor S A) (θ : S ≃ S)
    (hθ : ∀ x, θ (θ x) = x) (hp : ∀ x, 0 < π x) (hs : Stationary π P) (he : SensorOK E)
    (hθπ : ∀ x, π (θ x) = π x) (hE : ∀ x a, E (θ x) a = E x a) (hbal : GeneralBalance π P θ)
    (k : ℕ) (g : I → (Fin k → A) → ℝ) (g' : J → (Fin k → A) → ℝ) (h : A → ℝ)
    (hC : observedCross π P E k g g (fun _ => 1) = 0)
    (hJ : Function.Injective (observedCross π P E k g g h).mulVecLin)
    (hG : Resources.PosDefGram (observedCross π P E k g' g' (fun _ => 1)))
    (horth : observedCross π P E k g g' (fun _ => 1) = 0) :
    2 * Fintype.card I + Fintype.card J ≤ Fintype.card S := by
  rw [observedCross_no_center π P E hp hs he] at hC hG horth
  rw [observedCross_factor π P E hp hs] at hJ
  exact hmm_state_lower_bound π P E θ hθ hp hθπ hE hbal k g g' h hC hJ hG horth

#print axioms adj_conj
#print axioms past_probe_eq
#print axioms midpoint_joint
#print axioms observedCross_factor
#print axioms equilibrium_raw_cross
#print axioms equilibrium_C_symmetric
#print axioms equilibrium_J_symmetric
#print axioms hmm_parity_lower_bound
#print axioms hmm_state_lower_bound
#print axioms observed_parity_lower_bound
#print axioms observed_state_lower_bound
#check observed_parity_lower_bound
#check observed_state_lower_bound
end LF03.Bridge
