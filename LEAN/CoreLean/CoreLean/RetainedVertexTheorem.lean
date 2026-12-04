import CoreLean.RetainedVertexBilinear
import CoreLean.RetainedVertexBounds
import CoreLean.RetainedVertexLocal
import CoreLean.RetainedLandauDivergenceSetup
import CoreLean.RetainedLandauOperatorsWeightedWide
import CoreLean.WalkDirichletSharedBounds

/-! The vertex lemma on the physical retained Dirichlet domain. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete SequenceSymmetry
  SmallFieldBlocks SFBounds WalkBridge
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "a" => aC S
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "RM[" S "]" => ((SeqDom.R S * SeqDom.L S ^ SeqDom.mM S : ℕ) : ℝ)

set_option maxRecDepth 5200 in
set_option maxHeartbeats 5000000 in
/-- The physical decomposition and local bounds at a retained background. -/
theorem retained_vertex {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N) :
    RetainedVertexTheorem hG d := by
  intro hScalar hLayer hQ hV hTr hPlaq
  refine ⟨retainedVertexBilinear hG d, ?_⟩
  intro K ψ p A hK _ hψ _ _ J δ lam R P F lap w m k₀ k ψs
  have hComponents := retainedVertexBilinear_apply hG d K ψ p A
  have hm : m = mTilde a d.U K ψ p J lam := congrArg Prod.fst hComponents
  have hk₀ : k₀ = retainedVertexKzero d.U K ψ p A lam lap := congrArg (fun z => z.2.1) hComponents
  have hk : k = kV a d.U A lam K ψ p := congrArg (fun z => z.2.2) hComponents
  constructor
  · change dirichletDeltaPi S hG δ A =
      Ds2 a d.U (fun i j x => Complex.I • brk (K i j x) (lam x)) +
        D0L a d.U ((Complex.I / 2) • w + (Complex.I / 2) • P w +
          (1 / 2 : ℂ) • R (F (k₀ + Ds1L a d.U k))) + (1 / 2 : ℂ) • m
    rw [hm, hk₀, hk]
    exact retained_vertex_identity hG d hScalar hLayer hQ hV K hK ψ hψ p A
  · intro x weight
    obtain ⟨hBounds, hValue⟩ := retained_vertex_physical_bounds d.U hPlaq hTr K ψ p A lam lap x
    refine ⟨?_, ?_, ?_⟩
    · intro i
      obtain ⟨hv, hg⟩ := hBounds i
      rw [hm, hk]
      exact ⟨hv, hg, (retained_vertex_mTilde_expanded d.U K ψ p A lam lap x i).mono (by norm_num),
        (retained_vertex_k_expanded d.U K ψ p A lam lap x i).mono (by norm_num)⟩
    · rw [hk₀]
      exact hValue
    · rw [hk₀]
      exact (retained_vertex_kzero_expanded d.U K ψ p A lam lap x).mono (by norm_num)

set_option maxRecDepth 5200 in
set_option maxHeartbeats 5300000 in
-- The reference pair supplies the scalar units independently of the divergence source.
/-- The vertex lemma with the uniform wide-background hypotheses of the
physical propagator theorem. -/
theorem retained_vertex_of_wide_regular (T : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ m : ℕ, ∃ ϱ e : ℝ, 0 < e ∧
    ∀ S : SeqDom, S.L = T.L → m ≤ S.mM → 21 * S.L ≤ S.R → ϱ ≤ RM[S] →
      10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), S.IsWide ΩD →
      (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
      LatticeKappa.IsGField G U → S.toDomSeq.RegWide G S.mM U α₀ Set.univ →
    ∀ (X : Form1 N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α →
      RegCovFieldOn S Set.univ U X α → (∀ i x, X i x ∈ G.lieC) →
      (S.L : ℝ)^S.mM * α₀ + α ≤ e →
    let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
    (∀ (i : Fin 4) (x : Site (SequenceAverages.N0 S)) (Z : Mat), ‖Ad (V i x) Z‖ ≤ 2 * ‖Z‖ ∧
      ‖Ad (V i x)⁻¹ Z‖ ≤ 2 * ‖Z‖) →
    (∀ i j x, ‖(plaq V i j x : Mat) - 1‖ ≤ 1 / 4) →
    RetainedVertexAt hG (⟨fun _ => True, logM, V, 0, 1, S.ef ⁻¹' ΩD⟩ : Data S N) := by
  obtain ⟨mW, eW, _, _, _, ϱ, _, _, _, _, _, heW, _, _, _,
      _, _, _, _, _, _, _, _, _, _, hW⟩ :=
    retained_landau_weighted_pair_of_global_wide T G hGc hG hconn (a_sf := 1) (δ_base := 1)
      (c_f := 1) zero_lt_one zero_lt_one zero_lt_one
  obtain ⟨eQ, heQ, hSetup⟩ := retained_landau_divergence_setup_of_wide_regular G hG hGc hconn T.three_le_L
  let eReg := 1 / (32 * (T.L : ℝ))
  have heReg : 0 < eReg := by
    have hL : 0 < (T.L : ℝ) := by exact_mod_cast T.Lpos
    dsimp only [eReg]
    positivity
  refine ⟨max mW 5, ϱ, min eW (min eQ eReg), lt_min heW (lt_min heQ heReg), ?_⟩
  intro S hSL hm hR hϱ hTor ΩD hWide hGrid U α₀ hα₀ hU hReg X α hα hX hXc hSmall V hTr hPlaq
  have hm5 : 5 ≤ S.mM := (le_max_right _ _).trans hm
  have he : max 0 (0 + 4) ≤ S.mM - 1 := by omega
  have heM : S.mM - 1 + 1 ≤ S.mM := by omega
  obtain ⟨_, _, _, _, _, _, _, hn, _⟩ := retained_walk_product_geometry S 0 0 (S.mM - 1) he heM hR hTor
  obtain ⟨_, _, _, _, _, _, hData⟩ := hW (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨_, hPair, _⟩ := hData S hSL ((le_max_left _ _).trans hm) hR hTor hϱ hn ΩD hGrid hWide
    U α₀ hα₀ hU hReg X 0 α 0 hα (by norm_num) hXc (by
      intro i x
      exact (GaugeGroup.lieCSubmodule hG).zero_mem) hX
    (by simp) (by rw [add_zero]; exact hSmall.trans (min_le_left _ _))
  have hαReg : α ≤ eReg := ((le_add_of_nonneg_left (by positivity)).trans hSmall).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have hL : 0 < (T.L : ℝ) := by exact_mod_cast T.Lpos
  have hαs : 32 * (S.L : ℝ) * α ≤ 1 := by
    rw [show (S.L : ℝ) = T.L by exact_mod_cast hSL, mul_comm]
    apply (le_div_iff₀ (by positivity)).mp
    exact hαReg
  have hWide' := (retained_landau_wide_domain_conditions ΩD hWide).1
  have hX' : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α :=
    ⟨fun j i x _ => hX.value j i x trivial, fun j i k x _ _ => hX.difference j i k x trivial trivial⟩
  obtain ⟨_, hV, _, hQ⟩ := hSetup S hSL hR (by omega) ΩD hWide' U α₀ hα₀ hU
    (retained_landau_regWide_restrict ΩD U α₀ hReg) X (fun i x _ => hXc i x)
    α hα hαs hX' (hSmall.trans ((min_le_right _ _).trans (min_le_left _ _)))
  exact retained_vertex hG _ hPair.units.1 hPair.units.2.1 hQ hV hTr hPlaq

end

end CoreLean.WalkLocal
