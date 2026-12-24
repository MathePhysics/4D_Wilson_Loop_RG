module

public import CoreLean.RetainedDivergenceFixedPhysicalTranspose
public import CoreLean.RetainedLinearisingPair
public import CoreLean.RetainedDivergenceFixedReconstruction

@[expose] public section

/-! The linearising field and the transpose of the actual current. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  SmallFieldBlocks SFBounds BlockFormDirichlet Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Tensors" => Form2 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "V[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "spc[" x "]" => vectorBlockSpacing S x
local notation "RM" => ((S.R * S.L^S.mM : ℕ) : ℝ)

/-- The order-star and Hölder estimate for the actual change of variables. -/
theorem retainedDivergence_small_linearising_field (ΩD : Set Torus) (V : Cfg)
    (H : Rows[ΩD] →ₗ[ℂ] Forms) (D : Forms → Rows[ΩD]) (A : Forms)
    {β B κ a : ℝ} (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hsmall : κ * B * a ≤ 1)
    (hA : landauFieldNorm V (fun _ => 1) A ≤ a)
    (hD : retainedLinearisingLayerNorm ΩD (fun _ => 1) (D A) ≤ 2 * κ * V[A]^2)
    (hH : ∀ ν, retainedDivergenceFixedResponse V β (H ν) ≤ B * retainedLinearisingLayerNorm ΩD (fun _ => 1) ν) :
    let n := landauFieldNorm V (fun _ => 1) A
    let T := A - H (D A)
    retainedDivergenceFixedResponse V β (H (D A)) ≤ 2 * κ * B * n^2 ∧
    V[T - A] ≤ 2 * κ * B * n^2 ∧
    landauFieldNorm V (fun _ => 1) T ≤ 3 * n := by
  intro n T
  let v := H (D A)
  have hn : 0 ≤ n := landauFieldNorm_nonneg V _ (fun _ => zero_le_one) A
  have hV : 0 ≤ V[A] := retainedLinearisingValue_nonneg (fun _ => 1) (fun _ => zero_le_one) A
  have hv : retainedDivergenceFixedResponse V β v ≤ 2 * κ * B * n^2 := by
    calc
      _ ≤ B * retainedLinearisingLayerNorm ΩD (fun _ => 1) (D A) := hH _
      _ ≤ B * (2 * κ * V[A]^2) := mul_le_mul_of_nonneg_left hD hB
      _ ≤ B * (2 * κ * n^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hV (le_max_left _ _) 2) (by positivity)) hB
      _ = _ := by ring
  have hv' := (retainedDivergenceFixedResponse_field_le V β v).trans hv
  refine ⟨hv,?_,?_⟩
  · rw [show T - A = -v by dsimp only [T,v]; abel]
    exact (le_max_left _ _).trans ((landauFieldNorm_neg V _ v).trans_le hv')
  · have h₂ : (2 * κ * B) * n ≤ 2 := by
      have h := (mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ κ * B)).trans hsmall
      linarith only [h]
    have h₃ : 2 * κ * B * n^2 ≤ 2 * n := by
      rw [pow_two,← mul_assoc]
      exact mul_le_mul_of_nonneg_right h₂ hn
    exact (landauFieldNorm_sub_le V _ (fun _ => zero_le_one) A v).trans
      (by linarith only [hv'.trans h₃])

/-- In the interior of the linearising ball the physical equation holds
as an equality of analytic germs. -/
theorem retainedDivergence_linearising_local_equation (ΩD : Set Torus) (V : Cfg)
    (H : Rows[ΩD] →ₗ[ℂ] Forms) (D : Forms → Rows[ΩD]) {B θ r κ κ' : ℝ}
    (hL : RetainedLinearisingPairAt ΩD V H B θ r κ κ' D) (A : Forms)
    (hA : V[A] < retainedLinearisingRadius S.L r κ κ' B) :
    D =ᶠ[𝓝 A] fun Z => retainedConstraintRemainder ΩD V (Z - H (D Z)) := by
  have hc : Continuous (fun Z : Forms => V[Z]) := by
    have hEq : (fun Z : Forms => V[Z]) = (fun Z : Forms => ‖Z‖) ∘ retainedLinearisingFineScale S :=
      funext fun Z => (retainedLinearisingFineScale_norm Z).symm
    rw [hEq]
    exact continuous_norm.comp (retainedLinearisingFineScale S).continuous
  filter_upwards [hc.continuousAt.eventually_lt continuousAt_const hA] with Z hZ
  exact (hL.solves Z hZ.le).2

/-- The transpose of the given second entry is bounded by its actual
three source components in the weighted norms. -/
theorem retainedDivergence_current_transpose_bound (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (K : Tensors) (ψ : Scalars) (p : Forms) {B θ Csum β γ : ℝ}
    (hV : ∀ i x, V i x ∈ G.complexified)
    (hTrans : ∀ y : Bp S, VectorBlockTransports S V y 2) (hRM : 8 * (S.L : ℝ)^2 ≤ RM)
    (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hCsum : 0 ≤ Csum) (hγ : 0 ≤ γ)
    (hSum : ∀ c : Bp S, (∑ y : Bp S, Real.exp (-(θ * dB S y c))) ≤ Csum) :
    let J := landauDivergenceCurrent V K ψ p
    RetainedPairDivergenceWitness G V J β γ K ψ p →
    RetainedLinearisingHBound ΩD V (retainedLinearisingHpi hG ΩD V J) B θ →
    retainedLayerOrderThreeNorm ΩD (retainedLinearisingHpiTranspose hG ΩD V J J) ≤
      ((N : ℝ) * B * Csum * (36 + 8 * (S.L : ℝ)^2 * Real.exp (6 * θ))) * γ := by
  intro J hWitness hH
  have h := retained_divergence_operator_current_components V J β γ K ψ p hWitness
  obtain ⟨hK,hψ,hp⟩ := h
  have hK' (i j : Fin 4) (x : Fine) : spc[x]^2 * ‖K i j x‖ ≤ γ := by
    have hX := landauLocalHolder_unit_site_value V (fun i : Fin 4 × Fin 4 => K i.1 i.2) hK (i,j) x
    rw [mul_comm]
    exact (le_div_iff₀ (pow_pos (vectorBlockSpacing_pos S x) 2)).1 hX
  have hψ' (x : Fine) : spc[x]^2 * ‖ψ x‖ ≤ γ := by
    have hX := landauLocalHolder_unit_site_value V (fun _ : Unit => ψ) hψ () x
    rw [mul_comm]
    exact (le_div_iff₀ (pow_pos (vectorBlockSpacing_pos S x) 2)).1 hX
  have hp' (i : Fin 4) (x : Fine) : spc[x]^3 * ‖p i x‖ ≤ γ := by
    have hX := (landauValue_sample_le (fun _ => 1) (-3) p i x).trans hp
    simpa only [landauSiteWeight,one_mul,neg_neg,show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,Real.rpow_natCast] using hX
  have hBound := retained_divergence_Hpi_transpose hG ΩD V J hV hTrans hRM hB hθ hCsum hSum hH
    K ψ p hWitness.2.1 hγ hγ hγ hK' hψ' hp'
  have hCoeff : (N : ℝ) * (B * Csum * (32 * γ + (8 * (S.L : ℝ)^2 * Real.exp (6 * θ)) * γ + 4 * γ)) =
      ((N : ℝ) * B * Csum * (36 + 8 * (S.L : ℝ)^2 * Real.exp (6 * θ))) * γ := by ring
  rw [hCoeff] at hBound
  exact (retainedLayerOrderThreeNorm_le ΩD _ (by positivity)).2 hBound

end

end CoreLean.WalkLocal
