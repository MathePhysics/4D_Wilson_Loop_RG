module

public import CoreLean.BlockFormDirichletProjection
public import CoreLean.PropagatorsCorWideAverages
public import CoreLean.WalkDirichletWideHolderTransport

@[expose] public section

/-! Transport and support consequences of the retained propagator setup. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds SequenceAverages SequenceOperators
  Transports BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
/-- The wide regular setup supplies the short covariant transports and
the preservation of scalar support used by the Landau divergence proof. -/
theorem retained_landau_divergence_setup_of_wide_regular (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) {L : ℕ} (hL : 3 ≤ L) :
    ∃ a : ℝ, 0 < a ∧
    ∀ S : SeqDom, S.L = L → 21 * S.L ≤ S.R → 2 ≤ S.mM →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ → LatticeKappa.IsGField G U →
      S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
    ∀ (X : Form1 N (SequenceAverages.N0 S)),
      (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X μ x ∈ G.lieC) →
    ∀ α₁ : ℝ, 0 ≤ α₁ → 32 * (S.L : ℝ) * α₁ ≤ 1 →
      RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ →
      (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a →
    let D := S.ef ⁻¹' ΩD
    let V := AverageHolo.moveC U (truncD S D X)
    8 * (S.L : ℝ)^2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
    (∀ μ x, V μ x ∈ G.complexified) ∧
    (∀ y : Bp S, VectorBlockTransports S V y 2) ∧
    ∀ f : Form0 N (SequenceAverages.N0 S), piF0 hG D f = f →
      piB S hG D (Qpseq S (fun _ => True) logM V f) = Qpseq S (fun _ => True) logM V f := by
  obtain ⟨a, ha, hAvg⟩ := Wf_analyticAt_and_good_of_wide_regular G hGc hconn L hL
  refine ⟨a, ha, ?_⟩
  intro S hSL hR hM ΩD hWide U α₀ hα₀ hU hRegU X hX α₁ hα₁ hαs hRegX hSmall D V
  have hPow (m : ℕ) (hm : 2 ≤ m) : S.L^2 ≤ S.L^m := Nat.pow_le_pow_right S.Lpos hm
  have hLpos : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hL₃ := S.three_le_L
  have hSize : 8 * (S.L : ℝ)^2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hR' : 8 ≤ S.R := by omega
    exact_mod_cast (Nat.mul_le_mul hR' (hPow S.mM hM))
  have hn (l : ℕ) : 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l := by
    unfold MultiscaleAverages.nn
    rw [← L_eq S]
    have hL' := L_eq S
    have hM' : 2 ≤ S.mT + (S.k - l) := by have h := S.mM_le; omega
    have hP := hPow _ hM'
    have hB : 2 * S.L ≤ S.L ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (by omega)
    exact (show 4 * hS S + 4 ≤ 2 * (2 * S.L) by omega).trans
      (Nat.mul_le_mul_left 2 (hB.trans hP))
  obtain ⟨hV, hAvgV⟩ := hAvg S hSL hR hn hWide U α₀ hα₀ hU hRegU X hX α₁ hα₁ hRegX hSmall
  refine ⟨hSize, hV, ?_, ?_⟩
  · let Y := truncD S D X
    have he : expMul 1 Y U = V := by
      funext μ x
      change expU ((Complex.I * 1) • Y μ x) * U μ x = expU (Complex.I • Y μ x) * U μ x
      rw [mul_one]
    rw [← he]
    have hRegY := regCovField_truncD G hU hα₁ hWide hRegX
    have hRegA : RegA S.toDomSeq Y α₁ := by
      intro i _ μ x hx hx'
      exact (le_div_iff₀ (pow_pos hLpos i)).2 (by
        rw [mul_comm]
        exact hRegY.value i μ x (Set.mem_univ x) (S.mem_toDomSeq_Ω.mp hx)
          (S.mem_toDomSeq_Ω.mp hx'))
    have hRM : 3 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
      have hL' : (3 : ℝ) ≤ S.L := by exact_mod_cast hL₃
      nlinarith only [hSize, hL', sq_nonneg ((S.L : ℝ) - 3)]
    exact vectorBlockTransports_expMul hRM Y U (fun μ x => G.unitary _ (hU μ x)) hαs hRegA
  · exact scalar_average_retained S hG V D (fun x hx => (hWide.hwide x hx).1)
      (fun y hy x _ => ((hAvgV y hy).2.2 x).1)

end

end CoreLean.WalkLocal
