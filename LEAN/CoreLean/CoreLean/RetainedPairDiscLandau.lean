module

public import CoreLean.RetainedPairDiscApplications
public import CoreLean.RetainedLandauDivergenceConclusion

@[expose] public section

/-! The Landau divergence proposition applied on the exact pair disc. -/
namespace CoreLean.WalkLocal

open Lattices LatticeKappa SeqDom SequenceAverages SequenceOperators PairConcrete SmallFieldBlocks SFBounds Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "logM" => fun v : Matˣ => LogM (v : Mat)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3100000 in
set_option linter.defProp false in
/-- Apply the divergence proposition to sources at the exact disc
configuration. The conclusion is the existing physical contraction,
series, analyticity, and source estimates at that configuration. -/
def retained_pair_disc_landau_divergence_at {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U : Cfg} (hU : IsGField G U) (X : Forms) (z : ℂ)
    {α₀ α₁ εp abar c4 r β B₀ Bβ B'₀ B'β C_Q γ : ℝ}
    (hApp : RetainedPairDiscApplications hG ΩD U X z α₀ α₁ εp abar c4 r β B₀ Bβ B'₀ B'β C_Q)
    (hSupp : ∀ μ x, x ∉ nearD S (S.ef ⁻¹' ΩD) → X μ x = 0)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hR : 21 * S.L ≤ S.R) (hmM : 2 ≤ S.mM)
    (hLog : 32 * Real.log S.L / r ≤ RM) (hSum : S.toContSeq.r1 (1 / 2) (r / 2) ≤ RM)
    (hr : 0 < r) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀) (hγ : 0 ≤ γ)
    (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S)) (p : Forms)
    (hAnti : ∀ μ ν x, K ν μ x = -K μ ν x) (hKLie : ∀ μ ν x, K μ ν x ∈ G.lieC)
    (hψLie : ∀ x, ψ x ∈ G.lieC) (hpLie : ∀ μ x, p μ x ∈ G.lieC)
    (hK : landauLocalHolderNorm (retainedPairDiscField S U X z) (fun _ => 1) β (-2)
      (fun i : Fin 4 × Fin 4 => K i.1 i.2) ≤ γ)
    (hψ : landauLocalHolderNorm (retainedPairDiscField S U X z) (fun _ => 1) β (-2) (fun (_ : Unit) => ψ) ≤ γ)
    (hp : landauValueNorm (fun _ => 1) (-3) p ≤ γ) :=
  let D := S.ef ⁻¹' ΩD
  let Y := retainedPairDiscRelative S X z
  let cz := retainedPairDiscRadius S.L abar c4
  let c := S.toContSeq.c1 (1 / 2) (r / 2)
  let V := AverageHolo.moveC U (truncD S D Y)
  have hTrunc : truncD S D Y = Y := retained_pair_disc_relative_truncD_eq D X hSupp z
  have hMove : V = retainedPairDiscField S U X z := by
    change AverageHolo.moveC U (truncD S D Y) = AverageHolo.moveC U Y
    rw [hTrunc]
  have hReg : RegCovFieldOn S (nearD S D) U Y cz :=
    ⟨fun j μ x _ => hApp.geometry.regular.value j μ x (Set.mem_univ x),
      fun j μ ν x _ _ => hApp.geometry.regular.difference j μ ν x (Set.mem_univ x) (Set.mem_univ _)⟩
  have hcz : 0 ≤ cz := alpha_nonneg S.toDomSeq (retained_pair_disc_regA U X z hApp.geometry.regular)
  have hTr : 32 * (S.L : ℝ) * cz ≤ 1 := by
    have hMon : cz ≤ 1 / (512 * (S.L : ℝ)^2) := (min_le_right _ _).trans (min_le_right _ _)
    have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have hSq : (S.L : ℝ) ≤ (S.L : ℝ)^2 := le_self_pow₀ hL (by omega)
    have H := (le_div_iff₀ (by positivity : (0 : ℝ) < 512 * (S.L : ℝ)^2)).1 hMon
    have H' := mul_le_mul_of_nonneg_right hSq hcz
    nlinarith only [H, H']
  have hScale : 4 * Real.log S.L ≤ (r / 8) * RM := by
    have H := (div_le_iff₀ hr).1 hLog
    linarith only [H]
  have hSize : 8 * (S.L : ℝ)^2 ≤ RM := by
    have h₈ : 8 ≤ S.R := by have := S.Lpos; omega
    exact_mod_cast Nat.mul_le_mul h₈ (Nat.pow_le_pow_right S.Lpos hmM)
  have hc : 0 ≤ c := zero_le_one.trans (S.toContSeq.one_le_c1 (by norm_num) (by positivity))
  have hRow (y : Bp S) : (∑ p : Bp S, Real.exp (-((r / 2 - 2 * (r / 8)) * dB S y p))) ≤ c :=
    retained_global_row_sum (δ := r / 2) hr hSum le_rfl y
  have hV : ∀ μ x, V μ x ∈ G.complexified := by rw [hMove]; exact hApp.complexified
  have hTrans : ∀ y, VectorBlockTransports S V y 2 := by rw [hMove]; exact hApp.geometry.transports
  have hQ : ∀ f : Scalars, piF0 hG D f = f → piB S hG D (Qpseq S (fun _ => True) logM V f) =
      Qpseq S (fun _ => True) logM V f := by rw [hMove]; exact hApp.scalar_average
  have hPlaq : ∀ j ≤ S.k, LatticePaths.PlaqBound V (S.toDomSeq.Ω j)
      ((1 / 4 : ℝ) * (a0 S / sp S.L S.k j)^2) := by
    rw [hMove]
    exact fun j hj => (hApp.geometry.plaquettes j hj).2
  have hK' : landauLocalHolderNorm V (fun _ => 1) β (-2) (fun i : Fin 4 × Fin 4 => K i.1 i.2) ≤ γ := by
    rw [hMove]
    exact hK
  have hψ' : landauLocalHolderNorm V (fun _ => 1) β (-2) (fun (_ : Unit) => ψ) ≤ γ := by
    rw [hMove]
    exact hψ
  retained_landau_divergence_of_physical_bounds hG Y hU hr hcz hTr hβ hβ₁ hγ hWide hReg hScale hSize
    hB₀ hBβ hB'₀ hc hRow K ψ p hAnti hKLie hψLie hpLie hApp.propagator
    hV hTrans hQ hPlaq hK' hψ' hp

end

end CoreLean.WalkLocal
