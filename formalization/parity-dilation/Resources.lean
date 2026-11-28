import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! P10-R03 Theorem 2, exact-equilibrium algebraic resource consequences.
Starting with the exact reflection matrices C=F*RF, J=F*RDF, not the
non-equilibrium entropy-rate inequality. No Hilbert-space spectral library
is required: an involution has explicit even/odd coordinate projections. -/
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace LF03.Resources

variable {S I J : Type*} [Fintype S] [Fintype I] [Fintype J]

def refl (π : S → ℝ) (θ : S ≃ S) (u v : S → ℝ) : ℝ := ∑ x, π x * u x * v (θ x)

def crossGram (π : S → ℝ) (θ : S ≃ S) (F : Matrix S I ℝ) (G : Matrix S J ℝ) : Matrix I J ℝ :=
  fun i j => refl π θ (fun x => F x i) (fun x => G x j)

def center (d : S → ℝ) (F : Matrix S I ℝ) : Matrix S I ℝ := fun x i => d x * F x i

def C (π : S → ℝ) (θ : S ≃ S) (F : Matrix S I ℝ) : Matrix I I ℝ := crossGram π θ F F

def pencilJ (π : S → ℝ) (θ : S ≃ S) (d : S → ℝ) (F : Matrix S I ℝ) : Matrix I I ℝ :=
  crossGram π θ F (center d F)

theorem refl_symm (π : S → ℝ) (θ : S ≃ S) (hθ : ∀ x, θ (θ x) = x)
    (he : ∀ x, π (θ x) = π x) (u v : S → ℝ) : refl π θ u v = refl π θ v u := by
  unfold refl
  apply Fintype.sum_equiv θ
  intro x
  rw [he, hθ]
  ring

theorem refl_add_left (π : S → ℝ) (θ : S ≃ S) (u v w : S → ℝ) :
    refl π θ (u + v) w = refl π θ u w + refl π θ v w := by
  unfold refl
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _; simp only [Pi.add_apply]; ring

theorem refl_add_right (π : S → ℝ) (θ : S ≃ S) (u v w : S → ℝ) :
    refl π θ u (v + w) = refl π θ u v + refl π θ u w := by
  unfold refl
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _; simp only [Pi.add_apply]; ring

theorem refl_right_eval (π : S → ℝ) (θ : S ≃ S) (u : S → ℝ) (G : Matrix S J ℝ) (b : J → ℝ) :
    refl π θ u (G.mulVecLin b) = ∑ j, refl π θ u (fun x => G x j) * b j := by
  simp only [refl, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro x _; ring

theorem refl_left_eval (π : S → ℝ) (θ : S ≃ S) (F : Matrix S I ℝ) (a : I → ℝ) (v : S → ℝ) :
    refl π θ (F.mulVecLin a) v = ∑ i, a i * refl π θ (fun x => F x i) v := by
  simp only [refl, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro x _; ring

theorem gram_eval (π : S → ℝ) (θ : S ≃ S) (F : Matrix S I ℝ) (G : Matrix S J ℝ)
    (a : I → ℝ) (b : J → ℝ) :
    refl π θ (F.mulVecLin a) (G.mulVecLin b) = ∑ i, a i * ((crossGram π θ F G).mulVecLin b) i := by
  rw [refl_left_eval]
  apply Finset.sum_congr rfl; intro i _
  rw [refl_right_eval]
  rfl

theorem center_eval (d : S → ℝ) (F : Matrix S I ℝ) (a : I → ℝ) :
    (center d F).mulVecLin a = fun x => d x * F.mulVecLin a x := by
  funext x
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, center, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; ring

theorem pencil_eval (π : S → ℝ) (θ : S ≃ S) (d : S → ℝ) (F : Matrix S I ℝ)
    (a : I → ℝ) (i : I) :
    (pencilJ π θ d F).mulVecLin a i = refl π θ (fun x => F x i) (fun x => d x * F.mulVecLin a x) := by
  rw [← center_eval, refl_right_eval]
  rfl

-- Nonsingularity of J forces the conditional probe map F to be injective.
theorem probe_injective (π : S → ℝ) (θ : S ≃ S) (d : S → ℝ) (F : Matrix S I ℝ)
    (hJ : Function.Injective (pencilJ π θ d F).mulVecLin) : Function.Injective F.mulVecLin := by
  intro a b h
  apply hJ
  funext i
  rw [pencil_eval, pencil_eval, h]

theorem probe_isotropic (π : S → ℝ) (θ : S ≃ S) (F : Matrix S I ℝ)
    (hC : C π θ F = 0) (a b : I → ℝ) : refl π θ (F.mulVecLin a) (F.mulVecLin b) = 0 := by
  rw [gram_eval]
  change ∑ i, a i * (C π θ F).mulVecLin b i = 0
  rw [hC]
  simp

-- Finite sign coordinates: one negative coordinate per two-cycle, one
-- positive coordinate per two-cycle or fixed point. The linear order only
-- chooses the representatives; for a finite state space it can be arbitrary.
section Signs
variable [LinearOrder S]

abbrev NegRep (θ : S ≃ S) := {x : S // θ x < x}
abbrev PosRep (θ : S ≃ S) := {x : S // x ≤ θ x}
instance (θ : S ≃ S) : Fintype (NegRep θ) := inferInstanceAs (Fintype {x : S // θ x < x})
instance (θ : S ≃ S) : Fintype (PosRep θ) := inferInstanceAs (Fintype {x : S // x ≤ θ x})

def pairCount (θ : S ≃ S) : ℕ := Fintype.card (NegRep θ)

-- Explicitly verify that each nonfixed involution orbit has exactly one
-- larger representative, while a fixed point has none.
theorem pair_representative (θ : S ≃ S) (hθ : ∀ x, θ (θ x) = x) (x : S)
    (hne : θ x ≠ x) : (θ x < x ∨ θ (θ x) < θ x) ∧ ¬(θ x < x ∧ θ (θ x) < θ x) := by
  rw [hθ]
  constructor
  · exact lt_or_gt_of_ne hne
  · intro h; exact (lt_asymm h.1 h.2)

theorem sign_card (θ : S ≃ S) : Fintype.card (PosRep θ) = Fintype.card S - pairCount θ := by
  unfold pairCount
  let e : PosRep θ ≃ {x : S // ¬ θ x < x} := Equiv.subtypeEquivRight (fun x => not_lt.symm)
  rw [Fintype.card_congr e]
  exact Fintype.card_subtype_compl (fun x => θ x < x)

def negProj (θ : S ≃ S) : (S → ℝ) →ₗ[ℝ] (NegRep θ → ℝ) where
  toFun v x := v x.val - v (θ x.val)
  map_add' u v := by funext x; simp only [Pi.add_apply]; ring
  map_smul' c v := by funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

def posProj (θ : S ≃ S) : (S → ℝ) →ₗ[ℝ] (PosRep θ → ℝ) where
  toFun v x := v x.val + v (θ x.val)
  map_add' u v := by funext x; simp only [Pi.add_apply]; ring
  map_smul' c v := by funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem neg_zero_even (θ : S ≃ S) (hθ : ∀ x, θ (θ x) = x) (v : S → ℝ)
    (h : negProj θ v = 0) : ∀ x, v (θ x) = v x := by
  intro x
  rcases lt_trichotomy (θ x) x with hl | he | hg
  · have hh := congrFun h (⟨x, hl⟩ : NegRep θ)
    change v x - v (θ x) = 0 at hh
    linarith
  · rw [he]
  · have hl' : θ (θ x) < θ x := by rw [hθ]; exact hg
    have hh := congrFun h (⟨θ x, hl'⟩ : NegRep θ)
    change v (θ x) - v (θ (θ x)) = 0 at hh
    rw [hθ] at hh
    linarith

theorem pos_zero_odd (θ : S ≃ S) (hθ : ∀ x, θ (θ x) = x) (v : S → ℝ)
    (h : posProj θ v = 0) : ∀ x, v (θ x) = -v x := by
  intro x
  by_cases hl : x ≤ θ x
  · have hh := congrFun h (⟨x, hl⟩ : PosRep θ)
    change v x + v (θ x) = 0 at hh
    linarith
  · have hl' : θ x ≤ θ (θ x) := by rw [hθ]; exact (lt_of_not_ge hl).le
    have hh := congrFun h (⟨θ x, hl'⟩ : PosRep θ)
    change v (θ x) + v (θ (θ x)) = 0 at hh
    rw [hθ] at hh
    linarith

def energy (π : S → ℝ) (v : S → ℝ) : ℝ := ∑ x, π x * v x ^ 2

theorem energy_nonneg (π : S → ℝ) (hp : ∀ x, 0 < π x) (v : S → ℝ) : 0 ≤ energy π v :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hp x).le (sq_nonneg (v x))

theorem energy_eq_zero (π : S → ℝ) (hp : ∀ x, 0 < π x) (v : S → ℝ)
    (h : energy π v = 0) : v = 0 := by
  have hh := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun x => π x * v x ^ 2) (fun x _ => mul_nonneg (hp x).le (sq_nonneg (v x)))).mp h
  funext x
  by_contra hx
  have hpos := mul_pos (hp x) (sq_pos_of_ne_zero hx)
  exact (ne_of_gt hpos) (hh x (Finset.mem_univ x))

theorem even_refl_energy (π : S → ℝ) (θ : S ≃ S) (v : S → ℝ) (h : ∀ x, v (θ x) = v x) :
    refl π θ v v = energy π v := by
  unfold refl energy
  apply Finset.sum_congr rfl; intro x _; rw [h]; ring

theorem odd_refl_energy (π : S → ℝ) (θ : S ≃ S) (v : S → ℝ) (h : ∀ x, v (θ x) = -v x) :
    refl π θ v v = -energy π v := by
  unfold refl energy
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro x _; rw [h]; ring

-- Every isotropic probe span injects into the negative sign coordinates.
theorem parity_lower_bound (π : S → ℝ) (θ : S ≃ S) (hθ : ∀ x, θ (θ x) = x)
    (hp : ∀ x, 0 < π x) (d : S → ℝ) (F : Matrix S I ℝ)
    (hC : C π θ F = 0) (hJ : Function.Injective (pencilJ π θ d F).mulVecLin) :
    Fintype.card I ≤ pairCount θ := by
  let f := (negProj θ).comp F.mulVecLin
  have hF := probe_injective π θ d F hJ
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro a ha
    have he := neg_zero_even θ hθ (F.mulVecLin a) ha
    have hz := probe_isotropic π θ F hC a a
    rw [even_refl_energy π θ _ he] at hz
    exact (F.mulVecLin.map_eq_zero_iff hF).mp (energy_eq_zero π hp _ hz)
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  simpa [pairCount] using hd

-- Additional probes: their reflected Gram is positive definite and the
-- cross Gram with the isotropic probes vanishes. These are matrix conditions.
def PosDefGram (M : Matrix J J ℝ) : Prop :=
  ∀ b : J → ℝ, b ≠ 0 → 0 < ∑ j, b j * M.mulVecLin b j

def combined (F : Matrix S I ℝ) (G : Matrix S J ℝ) : (I ⊕ J → ℝ) →ₗ[ℝ] (S → ℝ) :=
  F.mulVecLin.comp (LinearMap.funLeft ℝ ℝ Sum.inl) +
    G.mulVecLin.comp (LinearMap.funLeft ℝ ℝ Sum.inr)

theorem positive_index_lower_bound (π : S → ℝ) (θ : S ≃ S) (hθ : ∀ x, θ (θ x) = x)
    (he : ∀ x, π (θ x) = π x) (hp : ∀ x, 0 < π x) (d : S → ℝ)
    (F : Matrix S I ℝ) (G : Matrix S J ℝ)
    (hC : C π θ F = 0) (hJ : Function.Injective (pencilJ π θ d F).mulVecLin)
    (hG : PosDefGram (C π θ G)) (horth : crossGram π θ F G = 0) :
    Fintype.card I + Fintype.card J ≤ Fintype.card (PosRep θ) := by
  let f := (posProj θ).comp (combined F G)
  have hF := probe_injective π θ d F hJ
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro a ha
    let a₁ : I → ℝ := fun i => a (.inl i)
    let a₂ : J → ℝ := fun j => a (.inr j)
    let u := F.mulVecLin a₁
    let v := G.mulVecLin a₂
    have hcomb : combined F G a = u + v := rfl
    have hodd := pos_zero_odd θ hθ (combined F G a) ha
    rw [hcomb] at hodd
    have hu : refl π θ u u = 0 := probe_isotropic π θ F hC a₁ a₁
    have huv : refl π θ u v = 0 := by
      change refl π θ (F.mulVecLin a₁) (G.mulVecLin a₂) = 0
      rw [gram_eval, horth]
      simp
    have hvu : refl π θ v u = 0 := by rw [refl_symm π θ hθ he, huv]
    have htot : refl π θ (u + v) (u + v) = refl π θ v v := by
      rw [refl_add_left, refl_add_right, refl_add_right, hu, huv, hvu]; ring
    have hnonpos : refl π θ (u + v) (u + v) ≤ 0 := by
      rw [odd_refl_energy π θ _ hodd]
      linarith [energy_nonneg π hp (u + v)]
    have ha₂ : a₂ = 0 := by
      by_cases hne : a₂ = 0
      · exact hne
      exfalso
      have hg := hG a₂ hne
      have hpos : 0 < refl π θ v v := by
        change 0 < refl π θ (G.mulVecLin a₂) (G.mulVecLin a₂)
        rw [gram_eval]; exact hg
      rw [htot] at hnonpos
      linarith
    have hv : v = 0 := by change G.mulVecLin a₂ = 0; rw [ha₂, map_zero]
    rw [hv, add_zero] at hodd
    have hzero := hu
    rw [odd_refl_energy π θ _ hodd] at hzero
    have huz : u = 0 := energy_eq_zero π hp u (by linarith)
    have ha₁ : a₁ = 0 := (F.mulVecLin.map_eq_zero_iff hF).mp huz
    funext x
    cases x with
    | inl i => exact congrFun ha₁ i
    | inr j => exact congrFun ha₂ j
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  simpa [Fintype.card_sum] using hd

theorem state_lower_bound (π : S → ℝ) (θ : S ≃ S) (hθ : ∀ x, θ (θ x) = x)
    (he : ∀ x, π (θ x) = π x) (hp : ∀ x, 0 < π x) (d : S → ℝ)
    (F : Matrix S I ℝ) (G : Matrix S J ℝ)
    (hC : C π θ F = 0) (hJ : Function.Injective (pencilJ π θ d F).mulVecLin)
    (hG : PosDefGram (C π θ G)) (horth : crossGram π θ F G = 0) :
    2 * Fintype.card I + Fintype.card J ≤ Fintype.card S := by
  have hn := parity_lower_bound π θ hθ hp d F hC hJ
  have hp' := positive_index_lower_bound π θ hθ he hp d F G hC hJ hG horth
  rw [sign_card] at hp'
  omega

end Signs

#print axioms gram_eval
#print axioms probe_injective
#print axioms probe_isotropic
#print axioms pair_representative
#print axioms parity_lower_bound
#print axioms positive_index_lower_bound
#print axioms state_lower_bound
end LF03.Resources
