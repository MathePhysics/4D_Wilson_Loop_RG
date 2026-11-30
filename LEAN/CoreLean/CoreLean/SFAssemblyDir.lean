/-
`thm:small-field` for a Dirichlet domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻` (BALABAN_CORE.tex, `def:dirichlet-domain`), part by
part: the Dirichlet theorems at a small field, with `M ≥ M_sf`, `R ≥ 21L`, and `α₁ ≤ a_sf` in the place of their
hypotheses (`small_field_setting`; the scalar hypotheses depend on the domain only through `Ω_1 ⊂ Ω_D`, which
`Ω_1 ⊂ Ω_D⁻` implies, `ScalarHyp.toDir`). The rates are `δ₀ = dsf0`, `δ₁ = dsf1`; where a conclusion contains a constant
of the Dirichlet theorem or the size `η` of the transports, it is stated with that number, which depends on `L`, `N`,
`G` only.
-/
import CoreLean.SFAssembly
import CoreLean.SFDirichletBlock
import CoreLean.SFDirichletBlockPos
import CoreLean.SFDirichletCov
import CoreLean.SFDirichletTorus1
import CoreLean.SFDirichletTorus10
import CoreLean.SFDirichletTorus2
import CoreLean.SFDirichletTorus3
import CoreLean.SFDirichletTorus4
import CoreLean.SFDirichletTorus5
import CoreLean.SFDirichletTorus6
import CoreLean.SFDirichletTorus7
import CoreLean.SFDirichletTorus8
import CoreLean.SFDirichletTorus9

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open AverageHolo AxialReference AxialStraightLattice BlockPaths Blocks BoxGeometry CompressedInverse ConcretePairing InteriorSchauder LatticeKappa LatticePaths Lattices LocalLaplacian MeanTransports MultiscaleAverages NormedSpace PartitionUnity RegularAverages RelativeAverage SFAnalytic SFBox SFBox.SeqDomBox SFLocal SeqDom SequenceIndex SequenceOperators SmallFieldBlocks SmallFieldCoercivity SmallFieldDecay StraightExtension Transports

variable {N : ℕ}

/-- The scalar hypotheses for the domain `Ω_D` from those of the torus, when `Ω_1 ⊂ Ω_D⁻`. -/
lemma ScalarHyp.toDir {S : SeqDom} {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
    {W : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {η δ : ℝ}
    (H : ScalarHyp S X α₁ W η Set.univ δ) {ΩD : Set (Site (SequenceAverages.N0 S))}
    (hwide : ∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) : ScalarHyp S X α₁ W η ΩD δ :=
  { H with hD := fun x hx => (hwide x hx).1 }

set_option maxHeartbeats 6400000 in
/-- `DeltaA_Gs_pos_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem DeltaA_Gs_pos_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        (∀ μ x, X μ x ∈ G.lie) → ∀ J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ), (∀ μ x, J μ x ∈ G.lie) → SequenceOperators.piF1 hG ΩD J = J → J ≠ 0 → ((pairForm1 ((SequenceAverages.a0 S : ℝ) : ℂ) (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') J) J).im = 0 ∧ 0 < (pairForm1 ((SequenceAverages.a0 S : ℝ) : ℂ) (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') J) J).re) ∧ (∀ μ x, GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') J μ x ∈ G.lie) ∧ ((pairForm1 ((SequenceAverages.a0 S : ℝ) : ℂ) (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') J) J).im = 0 ∧ 0 < (pairForm1 ((SequenceAverages.a0 S : ℝ) : ℂ) (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') J) J).re) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, Koₜ, Cₜ, Koₚₜ, Cₚₜ, _, _, _, hT⟩ := DeltaA_Gs_pos_dir ((L - 1) / 2) (by omega) G hGc hG hN
  obtain ⟨a, ha, hX⟩ := hA cₜ Koₜ Cₜ Koₚₜ Cₚₜ (by assumption)
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  skip
  exact hT S hSh hMC.hRM2' hMC.hRM18 hMC.hRM11 hMC.hR1' hMC.hn hGG ΩD (H.toDir hwide) hwide (hγ ▸ hsmallT) hXc hαc hKαc hKαc' hε' hα512 hω hαZ hMC.hM hMC.hR hMC.hRMb hMC.hRMs4 hsmallT hT0 hMC.hRMθs hMC.hRMθc hMC.hRMc hMC.hRMa hMC.hRMq hMC.hRMq2 hMC.hRMs8 hMC.hRMc8 hMC.hRMd2 hMC.hRMds hMC.hRMp2 hMC.hRMps hMC.hRMsum hMC.hRMsum2 hMC.hRMss hMC.hR1 hMC.hRM2' hMC.hRMn hMC.hcutS (esf_pos S) hε1 hMC.hΘ (dsf1_pos S N) (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) hMC.hRMs₁ hMC.hRM1₁ hMC.hRMF hcD hc0 (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') 

set_option maxHeartbeats 6400000 in
/-- `DeltaA_analyticAt_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem DeltaA_analyticAt_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ (A : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)), AnalyticAt ℂ (fun X' => DeltaAD S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX X') 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') A) X := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := DeltaA_analyticAt_dir ((L - 1) / 2) (by omega) G hGc hN hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro A
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hXc hαc (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') A

set_option maxHeartbeats 6400000 in
/-- `DeltaP_pos_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem DeltaP_pos_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ (hXr : ∀ μ x, X μ x ∈ G.lie) (lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ), (∀ x, lam x ∈ G.lie) → lam ≠ 0 → (SequenceOperators.pairForm0 (((SequenceAverages.a0 S : ℝ) : ℂ)) (SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 lam) lam).im = 0 ∧ 0 < (SequenceOperators.pairForm0 (((SequenceAverages.a0 S : ℝ) : ℂ)) (SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 lam) lam).re := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := DeltaP_pos_dir ((L - 1) / 2) (by omega) G hGc hN
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro hXr lam
  exact hT S hSh hMC.hRM2' hMC.hn ΩD (H.toDir hwide) hwide hXr hαc lam

set_option maxHeartbeats 6400000 in
/-- `Gp_Dbw_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gp_Dbw_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' x : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y) {lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hsupp : ∀ x', x' ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ Λ) (ν : Fin 4), hs (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD lam) x) ≤ SequenceAverages.a0 S * (2 * S.L * Real.exp (7 / 8 * (dsf0 S) * (S.L + 4)) * Cg S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * ((S.L : ℝ) ^ (S.toDomSeq).sc y * Λ)) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Gp_Dbw_dir ((L - 1) / 2) (by omega) G hGc hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y' x hy hy' hx lam Λ hΛ hsupp hbd ν
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hXc hαc hy hy' hx hΛ hsupp hbd ν

set_option maxHeartbeats 6400000 in
/-- `Gp_Dstar_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gp_Dstar_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' x : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hsupp : ∀ μ x', x' ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Λ), hs (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam) x) ≤ SequenceAverages.a0 S * (Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * ((S.L : ℝ) ^ (S.toDomSeq).sc y * Λ)) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Gp_Dstar_dir ((L - 1) / 2) (by omega) G hGc hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y' x hy hy' hx lam Λ hΛ hsupp hbd
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hXc hαc hy hy' hx hΛ hsupp hbd

set_option maxHeartbeats 6400000 in
/-- `Gp_analyticAt_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gp_analyticAt_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ (f : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)), AnalyticAt ℂ (fun X' => SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX X') 1 ΩD f) X := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Gp_analyticAt_dir ((L - 1) / 2) (by omega) G hGc hN hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro f
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hXc hαc f

set_option maxHeartbeats 6400000 in
/-- `Gp_grad_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gp_grad_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' x : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y) {f : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hsupp : ∀ μ x', x' ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → f μ x' = 0) (hbd : ∀ μ x', hs (f μ x') ≤ Λ), hs (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (fun z => ∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (f μ) z) x) ≤ SequenceAverages.a0 S * (8 * Real.exp (7 / 8 * (dsf0 S) * (S.L + 2)) * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * ((S.L : ℝ) ^ (S.toDomSeq).sc y * Λ)) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Gp_grad_dir ((L - 1) / 2) (by omega) G hGc hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y' x hy hy' hx f Λ hΛ hsupp hbd
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hXc hαc hy hy' hx hΛ hsupp hbd

set_option maxHeartbeats 6400000 in
/-- `Gp_gradient_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gp_gradient_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' x : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y) {lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hsupp : ∀ x', x' ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ Λ) (ν : Fin 4), hs (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD lam) x) ≤ SequenceAverages.a0 S * (Cg S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * ((S.L : ℝ) ^ (S.toDomSeq).sc y * Λ)) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Gp_gradient_dir ((L - 1) / 2) (by omega) G hGc hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y' x hy hy' hx lam Λ hΛ hsupp hbd ν
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hXc hαc hy hy' hx hΛ hsupp hbd ν

set_option maxHeartbeats 6400000 in
/-- `Gp_holder_Dbw_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gp_holder_Dbw_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ detB S.toDomSeq) {lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {F : ℝ} (hF : 0 ≤ F) (hsupp : ∀ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ F) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi) (hζs : ∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi) (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) (ν : Fin 4), Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD lam) x) ≤ SequenceAverages.a0 S * Real.sqrt N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Khb S N (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β * (16 * (S.L : ℝ) ^ 4 * Csc S N) * (S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * F))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Gp_holder_Dbw_dir ((L - 1) / 2) (by omega) G hGc hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y' hy' lam F hF hsupp hbd β hβ0 hβ1 ζ Zβ Zi hZβ hZi hζs hζb hζm ν
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hXc hαc hy' hF hsupp hbd hβ0 hβ1 ζ hZβ hZi hζs hζb hζm ν

set_option maxHeartbeats 6400000 in
/-- `Gp_holder_Dstar_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gp_holder_Dstar_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ detB S.toDomSeq) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Γ : ℝ} (hΓ : 0 ≤ Γ) (hsupp : ∀ μ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Γ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi) (hζs : ∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi) (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β), Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam) x) ≤ SequenceAverages.a0 S * Real.sqrt N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Kv S N (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) β * (16 * (S.L : ℝ) ^ 3 * Csc S N) * (S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * Γ))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Gp_holder_Dstar_dir ((L - 1) / 2) (by omega) G hGc hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y' hy' lam Γ hΓ hsupp hbd β hβ0 hβ1 ζ Zβ Zi hZβ hZi hζs hζb hζm
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hXc hαc hy' hΓ hsupp hbd hβ0 hβ1 ζ hZβ hZi hζs hζb hζm

set_option maxHeartbeats 6400000 in
/-- `Gp_holder_fw_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gp_holder_fw_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ detB S.toDomSeq) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Γ : ℝ} (hΓ : 0 ≤ Γ) (hsupp : ∀ μ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Γ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi) (hζs : ∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi) (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β), Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ)) x) ≤ Ncb S * (SequenceAverages.a0 S * Real.sqrt N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Kv S N (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) β * (16 * (S.L : ℝ) ^ 3 * Csc S N) * (S.L : ℝ) ^ (S.toDomSeq).sc y * (Real.exp (7 / 8 * (dsf0 S) * (8 * (S.L : ℝ) ^ 2 + S.L + 4)) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y'))) * (2 * Γ))))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Gp_holder_fw_dir ((L - 1) / 2) (by omega) G hGc hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y' hy' lam Γ hΓ hsupp hbd β hβ0 hβ1 ζ Zβ Zi hZβ hZi hζs hζb hζm
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hXc hαc hy' hΓ hsupp hbd hβ0 hβ1 ζ hZβ hZi hζs hζb hζm

set_option maxHeartbeats 6400000 in
/-- `Gp_holder_grad_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gp_holder_grad_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ detB S.toDomSeq) {lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {F : ℝ} (hF : 0 ≤ F) (hsupp : ∀ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ F) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi) (hζs : ∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi) (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) (ν : Fin 4), Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD lam) x) ≤ SequenceAverages.a0 S * Real.sqrt N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Kh S N (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β * (16 * (S.L : ℝ) ^ 4 * Csc S N) * (S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * F))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Gp_holder_grad_dir ((L - 1) / 2) (by omega) G hGc hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y' hy' lam F hF hsupp hbd β hβ0 hβ1 ζ Zβ Zi hZβ hZi hζs hζb hζm ν
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hXc hαc hy' hF hsupp hbd hβ0 hβ1 ζ hZβ hZi hζs hζb hζm ν

set_option maxHeartbeats 6400000 in
/-- `Gp_holder_second_bw_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gp_holder_second_bw_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ detB S.toDomSeq) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Γ Λm β : ℝ} (hΓ : 0 ≤ Γ) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β < 1) (hsupp : ∀ μ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Γ) (hmod : ∀ μ (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi) (hζs : ∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi) (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) (ν : Fin 4), Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam)) x) ≤ (2 + 8 * α₁ * (S.L : ℝ) ^ 2) * (N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (K2h S N (dsf0 S) α₁ β * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * (Λm + Γ))))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Gp_holder_second_bw_dir ((L - 1) / 2) (by omega) G hGc hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y' hy' lam Γ Λm β hΓ hΛm hβ0 hβ1 hsupp hbd hmod ζ Zβ Zi hZβ hZi hζs hζb hζm ν
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hXc hαc hy' hΓ hΛm hβ0 hβ1 hsupp hbd hmod ζ hZβ hZi hζs hζb hζm ν

set_option maxHeartbeats 6400000 in
/-- `Gp_holder_second_bwfw_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gp_holder_second_bwfw_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ detB S.toDomSeq) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Γ Λm β : ℝ} (hΓ : 0 ≤ Γ) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β < 1) (hsupp : ∀ μ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Γ) (hmod : ∀ μ (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi) (hζs : ∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi) (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) (ν : Fin 4), Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (fun z => ∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ) z)) x) ≤ NW S * ((2 + 8 * α₁ * (S.L : ℝ) ^ 2) * (N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (K2h S N (dsf0 S) α₁ β * (Real.exp (7 / 8 * (dsf0 S) * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y'))) * (Lw S α₁ Γ Λm + 2 * Γ)))))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Gp_holder_second_bwfw_dir ((L - 1) / 2) (by omega) G hGc hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y' hy' lam Γ Λm β hΓ hΛm hβ0 hβ1 hsupp hbd hmod ζ Zβ Zi hZβ hZi hζs hζb hζm ν
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hXc hαc hy' hΓ hΛm hβ0 hβ1 hsupp hbd hmod ζ hZβ hZi hζs hζb hζm ν

set_option maxHeartbeats 6400000 in
/-- `Gp_holder_second_fw_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gp_holder_second_fw_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ detB S.toDomSeq) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Γ Λm β : ℝ} (hΓ : 0 ≤ Γ) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β < 1) (hsupp : ∀ μ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Γ) (hmod : ∀ μ (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi) (hζs : ∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi) (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) (ν : Fin 4), Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (fun z => ∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ) z)) x) ≤ NW S * (N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (K2h S N (dsf0 S) α₁ β * (Real.exp (7 / 8 * (dsf0 S) * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y'))) * (Lw S α₁ Γ Λm + 2 * Γ))))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Gp_holder_second_fw_dir ((L - 1) / 2) (by omega) G hGc hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y' hy' lam Γ Λm β hΓ hΛm hβ0 hβ1 hsupp hbd hmod ζ Zβ Zi hZβ hZi hζs hζb hζm ν
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hXc hαc hy' hΓ hΛm hβ0 hβ1 hsupp hbd hmod ζ hZβ hZi hζs hζb hζm ν

set_option maxHeartbeats 6400000 in
/-- `Gp_holder_second_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gp_holder_second_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ detB S.toDomSeq) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Γ Λm β : ℝ} (hΓ : 0 ≤ Γ) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β < 1) (hsupp : ∀ μ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Γ) (hmod : ∀ μ (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi) (hζs : ∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi) (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) (ν : Fin 4), Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam)) x) ≤ N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (K2h S N (dsf0 S) α₁ β * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * (Λm + Γ)))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Gp_holder_second_dir ((L - 1) / 2) (by omega) G hGc hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y' hy' lam Γ Λm β hΓ hΛm hβ0 hβ1 hsupp hbd hmod ζ Zβ Zi hZβ hZi hζs hζb hζm ν
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hXc hαc hy' hΓ hΛm hβ0 hβ1 hsupp hbd hmod ζ hZβ hZi hζs hζb hζm ν

set_option maxHeartbeats 6400000 in
/-- `Gp_l2_bw_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gp_l2_bw_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh) (hhs : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) {lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam x = 0) {lam' : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls' : ∀ μ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam' μ x = 0), √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD lam) x)) ≤ SequenceAverages.a0 S * (12 * S.L * (Real.exp (2 * (dsf0 S)) * Real.exp (-((dsf0 S) * S.dF y y')) * Hh) * (Csc S N * Real.exp (2 * (dsf0 S)) * ((S.L : ℝ) ^ (S.toDomSeq).sc y' * √(∑ x, hs2 (lam x))))) ∧ √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam')) x)) ≤ 12 * S.L * (Real.exp (2 * (dsf0 S)) * Real.exp (-((dsf0 S) * S.dF y y')) * Hh) * (Csc S N * Real.exp (2 * (dsf0 S)) * √(∑ x, ∑ μ : Fin 4, hs2 (lam' μ x))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Gp_l2_bw_dir ((L - 1) / 2) (by omega) G hGc hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y' hy hy' h Hh hHh hhs hhb lam hls lam' hls'
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hXc hαc hy hy' hHh hhs hhb hls hls'

set_option maxHeartbeats 6400000 in
/-- `Gp_l2_dual_bwfw_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gp_l2_dual_bwfw_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh) (hhs : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) {lam : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ κ ν x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam κ ν x = 0), √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (∑ κ : Fin 4, ∑ ν : Fin 4, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (lam κ ν))) x)) ≤ Hh * (K2Lb S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (lam κ ν x))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Gp_l2_dual_bwfw_dir ((L - 1) / 2) (by omega) G hGc hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y' hy hy' h Hh hHh hhs hhb lam hls
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hXc hαc hy hy' hHh hhs hhb hls

set_option maxHeartbeats 6400000 in
/-- `Gp_l2_dual_fwbw_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gp_l2_dual_fwbw_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh) (hhs : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) {lam : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ κ ν x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam κ ν x = 0), √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (∑ κ : Fin 4, ∑ ν : Fin 4, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (lam κ ν))) x)) ≤ Hh * (K2Lb S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (lam κ ν x))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Gp_l2_dual_fwbw_dir ((L - 1) / 2) (by omega) G hGc hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y' hy hy' h Hh hHh hhs hhb lam hls
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hXc hαc hy hy' hHh hhs hhb hls

set_option maxHeartbeats 6400000 in
/-- `Gp_l2_dual_fwfw_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gp_l2_dual_fwfw_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh) (hhs : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) {lam : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ κ ν x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam κ ν x = 0), √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (∑ κ : Fin 4, ∑ ν : Fin 4, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (lam κ ν))) x)) ≤ Hh * (K2Lb S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (lam κ ν x))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Gp_l2_dual_fwfw_dir ((L - 1) / 2) (by omega) G hGc hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y' hy hy' h Hh hHh hhs hhb lam hls
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hXc hαc hy hy' hHh hhs hhb hls

set_option maxHeartbeats 6400000 in
/-- `Gp_l2_dual_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gp_l2_dual_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh) (hhs : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) {lam : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ κ ν x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam κ ν x = 0), √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (∑ κ : Fin 4, ∑ ν : Fin 4, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (lam κ ν))) x)) ≤ Hh * (K2L S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (lam κ ν x))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Gp_l2_dual_dir ((L - 1) / 2) (by omega) G hGc hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y' hy hy' h Hh hHh hhs hhb lam hls
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hXc hαc hy hy' hHh hhs hhb hls

set_option maxHeartbeats 6400000 in
/-- `Gp_l2_fw_bw_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gp_l2_fw_bw_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh) (hhs : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ μ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam μ x = 0), √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ))) x)) ≤ 8 * (12 * S.L * (Real.exp (2 * (dsf0 S)) * (Real.exp ((dsf0 S) * (S.L + 2)) * Real.exp (-((dsf0 S) * S.dF y y'))) * Hh) * (4 * Csc S N * √(∑ x, ∑ μ : Fin 4, hs2 (lam μ x)))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Gp_l2_fw_bw_dir ((L - 1) / 2) (by omega) G hGc hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y' hy hy' h Hh hHh hhs hhb lam hls
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hXc hαc hy hy' hHh hhs hhb hls

set_option maxHeartbeats 6400000 in
/-- `Gp_l2_fw_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gp_l2_fw_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh) (hhs : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ μ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam μ x = 0), √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ)) x)) ≤ SequenceAverages.a0 S * (8 * ((S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (2 * (dsf0 S)) * (Real.exp ((dsf0 S) * (S.L + 2)) * Real.exp (-((dsf0 S) * S.dF y y'))) * Hh * (4 * Csc S N * √(∑ x, ∑ μ : Fin 4, hs2 (lam μ x))))) ∧ √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ))) x)) ≤ 8 * (3 * S.L * (Real.exp (2 * (dsf0 S)) * (Real.exp ((dsf0 S) * (S.L + 2)) * Real.exp (-((dsf0 S) * S.dF y y'))) * Hh) * (4 * Csc S N * √(∑ x, ∑ μ : Fin 4, hs2 (lam μ x)))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Gp_l2_fw_dir ((L - 1) / 2) (by omega) G hGc hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y' hy hy' h Hh hHh hhs hhb lam hls
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hXc hαc hy hy' hHh hhs hhb hls

set_option maxHeartbeats 6400000 in
/-- `Gp_l2_second_bw_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gp_l2_second_bw_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh) (hhs : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) {lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam x = 0), (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD lam)) x)) ≤ Hh * (K2Lb S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * √(∑ x, hs2 (lam x)))) ∧ (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD lam)) x)) ≤ Hh * (K2Lb S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * √(∑ x, hs2 (lam x)))) ∧ (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD lam)) x)) ≤ Hh * (K2Lb S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * √(∑ x, hs2 (lam x)))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Gp_l2_second_bw_dir ((L - 1) / 2) (by omega) G hGc hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y' hy hy' h Hh hHh hhs hhb lam hls
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hXc hαc hy hy' hHh hhs hhb hls

set_option maxHeartbeats 6400000 in
/-- `Gp_l2_second_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gp_l2_second_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh) (hhs : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) {lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam x = 0), √(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD lam)) x)) ≤ Hh * (K2L S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * √(∑ x, hs2 (lam x))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Gp_l2_second_dir ((L - 1) / 2) (by omega) G hGc hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y' hy hy' h Hh hHh hhs hhb lam hls
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hXc hαc hy hy' hHh hhs hhb hls

set_option maxHeartbeats 6400000 in
/-- `Gp_l2_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gp_l2_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh) (hhs : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) {lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam x = 0) {lam' : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls' : ∀ μ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam' μ x = 0), √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD lam x)) ≤ SequenceAverages.a0 S ^ 2 * ((S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (2 * (dsf0 S)) * Real.exp (-((dsf0 S) * S.dF y y')) * Hh * (Csc S N * Real.exp (2 * (dsf0 S)) * ((S.L : ℝ) ^ (S.toDomSeq).sc y' * √(∑ x, hs2 (lam x))))) ∧ √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD lam) x)) ≤ SequenceAverages.a0 S * (3 * S.L * (Real.exp (2 * (dsf0 S)) * Real.exp (-((dsf0 S) * S.dF y y')) * Hh) * (Csc S N * Real.exp (2 * (dsf0 S)) * ((S.L : ℝ) ^ (S.toDomSeq).sc y' * √(∑ x, hs2 (lam x))))) ∧ √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam') x)) ≤ SequenceAverages.a0 S * ((S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (2 * (dsf0 S)) * Real.exp (-((dsf0 S) * S.dF y y')) * Hh * (Csc S N * Real.exp (2 * (dsf0 S)) * √(∑ x, ∑ μ : Fin 4, hs2 (lam' μ x)))) ∧ √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam')) x)) ≤ 3 * S.L * (Real.exp (2 * (dsf0 S)) * Real.exp (-((dsf0 S) * S.dF y y')) * Hh) * (Csc S N * Real.exp (2 * (dsf0 S)) * √(∑ x, ∑ μ : Fin 4, hs2 (lam' μ x))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Gp_l2_dir ((L - 1) / 2) (by omega) G hGc hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y' hy hy' h Hh hHh hhs hhb lam hls lam' hls'
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hXc hαc hy hy' hHh hhs hhb hls hls'

set_option maxHeartbeats 6400000 in
/-- `Gp_lap_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gp_lap_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' x : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y) (hxD : x ∈ ΩD) {lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hsupp : ∀ x', x' ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ Λ), hs (Lap (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD lam) x) ≤ CDel S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * Λ := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Gp_lap_dir ((L - 1) / 2) (by omega) G hGc hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y' x hy hy' hx hxD lam Λ hΛ hsupp hbd
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hXc hαc hy hy' hx hxD hΛ hsupp hbd

set_option maxHeartbeats 6400000 in
/-- `Gp_pos_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gp_pos_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ (hXr : ∀ μ x, X μ x ∈ G.lie) (lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ), (∀ x, lam x ∈ G.lie) → piD ΩD lam = lam → lam ≠ 0 → (SequenceOperators.pairForm0 (((SequenceAverages.a0 S : ℝ) : ℂ)) (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD lam) lam).im = 0 ∧ 0 < (SequenceOperators.pairForm0 (((SequenceAverages.a0 S : ℝ) : ℂ)) (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD lam) lam).re := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Gp_pos_dir ((L - 1) / 2) (by omega) G hGc hN hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro hXr lam
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hXr hαc lam

set_option maxHeartbeats 6400000 in
/-- `Gp_second_bw_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gp_second_bw_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' x : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Gb Λm β : ℝ} (hGb : 0 ≤ Gb) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (hsupp : ∀ μ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Gb) (hmod : ∀ μ (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) (ν : Fin 4), hs (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam)) x) ≤ 2 * Real.exp (7 / 8 * (dsf0 S) * (S.L + 4)) * (SFBHyp.C2nd S N 1 (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β * (Λm + Gb)) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Gp_second_bw_dir ((L - 1) / 2) (by omega) G hGc hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y' x hy hy' hx lam Gb Λm β hGb hΛm hβ0 hβ1 hsupp hbd hmod ν
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hXc hαc hy hy' hx hGb hΛm hβ0 hβ1 hsupp hbd hmod ν

set_option maxHeartbeats 6400000 in
/-- `Gp_second_bwfw_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gp_second_bwfw_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' x : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Gb Λm β : ℝ} (hGb : 0 ≤ Gb) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (hsupp : ∀ μ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Gb) (hmod : ∀ μ (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) (ν : Fin 4), hs (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (fun z => ∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ) z)) x) ≤ 2 * Real.exp (7 / 8 * (dsf0 S) * (S.L + 4)) * (NW S * SFBHyp.C2nd S N 1 (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β * Real.exp (7 / 8 * (dsf0 S) * (16 * (S.L : ℝ) ^ 2 + S.L)) * (Lw S α₁ Gb Λm + 2 * Gb)) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Gp_second_bwfw_dir ((L - 1) / 2) (by omega) G hGc hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y' x hy hy' hx lam Gb Λm β hGb hΛm hβ0 hβ1 hsupp hbd hmod ν
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hXc hαc hy hy' hx hGb hΛm hβ0 hβ1 hsupp hbd hmod ν

set_option maxHeartbeats 6400000 in
/-- `Gp_second_fw_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gp_second_fw_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' x : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Gb Λm β : ℝ} (hGb : 0 ≤ Gb) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (hsupp : ∀ μ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Gb) (hmod : ∀ μ (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) (ν : Fin 4), hs (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (fun z => ∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ) z)) x) ≤ NW S * (SFBHyp.C2nd S N 1 (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β * (Real.exp (7 / 8 * (dsf0 S) * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y'))) * (Lw S α₁ Gb Λm + 2 * Gb)) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Gp_second_fw_dir ((L - 1) / 2) (by omega) G hGc hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y' x hy hy' hx lam Gb Λm β hGb hΛm hβ0 hβ1 hsupp hbd hmod ν
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hXc hαc hy hy' hx hGb hΛm hβ0 hβ1 hsupp hbd hmod ν

set_option maxHeartbeats 6400000 in
/-- `Gp_second_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gp_second_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' x : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Gb Λm β : ℝ} (hGb : 0 ≤ Gb) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (hsupp : ∀ μ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Gb) (hmod : ∀ μ (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) (ν : Fin 4), hs (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam)) x) ≤ SFBHyp.C2nd S N 1 (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * (Λm + Gb) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Gp_second_dir ((L - 1) / 2) (by omega) G hGc hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y' x hy hy' hx lam Gb Λm β hGb hΛm hβ0 hβ1 hsupp hbd hmod ν
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hXc hαc hy hy' hx hGb hΛm hβ0 hβ1 hsupp hbd hmod ν

set_option maxHeartbeats 6400000 in
/-- `Gp_values_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gp_values_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' x : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y) {lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hsupp : ∀ x', x' ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ Λ), hs (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD lam x) ≤ (SequenceAverages.a0 S) ^ 2 * (Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * ((S.L : ℝ) ^ (2 * (S.toDomSeq).sc y) * Λ)) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Gp_values_dir ((L - 1) / 2) (by omega) G hGc hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y' x hy hy' hx lam Λ hΛ hsupp hbd
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hXc hαc hy hy' hx hΛ hsupp hbd

set_option maxHeartbeats 6400000 in
/-- `Gs_analyticAt_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gs_analyticAt_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ), AnalyticAt ℂ (fun X' => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X') 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') J) X := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, Koₜ, Cₜ, Koₚₜ, Cₚₜ, _, _, _, hT⟩ := Gs_analyticAt_dir ((L - 1) / 2) (by omega) G hGc hG hN
  obtain ⟨a, ha, hX⟩ := hA cₜ Koₜ Cₜ Koₚₜ Cₚₜ (by assumption)
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  skip
  exact hT S hSh hMC.hRM2' hMC.hRM18 hMC.hRM11 hMC.hR1' hMC.hn hGG ΩD (H.toDir hwide) hwide (hγ ▸ hsmallT) hXc hαc hKαc hKαc' hε' hα512 hω hαZ hMC.hM hMC.hR hMC.hRMb hMC.hRMs4 hsmallT hT0 hMC.hRMθs hMC.hRMθc hMC.hRMc hMC.hRMa hMC.hRMq hMC.hRMq2 hMC.hRMs8 hMC.hRMc8 hMC.hRMd2 hMC.hRMds hMC.hRMp2 hMC.hRMps hMC.hRMsum hMC.hRMsum2 hMC.hRMss hMC.hR1 hMC.hRM2' hMC.hRMn hMC.hcutS (esf_pos S) hε1 hMC.hΘ (dsf1_pos S N) (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) hMC.hRMs₁ hMC.hRM1₁ hMC.hRMF hcD hc0 (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') 

set_option maxHeartbeats 6400000 in
/-- `Gs_bounds_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gs_bounds_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        (∀ {y y' z : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y → ∀ {J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {F Γ : ℝ}, 0 ≤ F → 0 ≤ Γ → (∀ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → J k x = 0) → (∀ μ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ x, nsq (fun k => J k x) ≤ F ^ 2) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) → √(nsq fun k => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (J + DsU S X K) k z) ≤ SequenceAverages.a0 S ^ 2 * (Cv S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * ((S.L : ℝ) ^ (2 * (S.toDomSeq).sc y) * F + (S.L : ℝ) ^ (S.toDomSeq).sc y * Γ))) ∧ (∀ {y y' z : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y → ∀ {J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {F : ℝ}, 0 ≤ F → (∀ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → J k x = 0) → (∀ x, nsq (fun k => J k x) ≤ F ^ 2) → ∀ ν : Fin 4, √(nsq fun k => Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (J + DsU S X 0) k) z) ≤ SequenceAverages.a0 S * (Cg S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * ((S.L : ℝ) ^ (S.toDomSeq).sc y * F + 0))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, Koₜ, Cₜ, Koₚₜ, Cₚₜ, _, _, _, hT⟩ := Gs_bounds_dir ((L - 1) / 2) (by omega) G hGc hG hN
  obtain ⟨a, ha, hX⟩ := hA cₜ Koₜ Cₜ Koₚₜ Cₚₜ (by assumption)
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  skip
  exact hT S hSh hMC.hRM2' hMC.hRM18 hMC.hRM11 hMC.hR1' hMC.hn hGG ΩD (H.toDir hwide) hwide (hγ ▸ hsmallT) hXc hαc hKαc hKαc' hε' hα512 hω hαZ hMC.hM hMC.hR hMC.hRMb hMC.hRMs4 hsmallT hT0 hMC.hRMθs hMC.hRMθc hMC.hRMc hMC.hRMa hMC.hRMq hMC.hRMq2 hMC.hRMs8 hMC.hRMc8 hMC.hRMd2 hMC.hRMds hMC.hRMp2 hMC.hRMps hMC.hRMsum hMC.hRMsum2 hMC.hRMss hMC.hR1 hMC.hRM2' hMC.hRMn hMC.hcutS (esf_pos S) hε1 hMC.hΘ (dsf1_pos S N) (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) hMC.hRMs₁ hMC.hRM1₁ hMC.hRMF hcD hc0 (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') 

set_option maxHeartbeats 6400000 in
/-- `Gs_fw_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gs_fw_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → ∀ {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)}, (∀ ν k x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → K ν k x = 0) → ∀ {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) → (∀ x, |h x| ≤ Hh) → (√(∑ x, h x ^ 2 * nsq fun k => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k x) ≤ SequenceAverages.a0 S ^ 2 * (8 * ((S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (2 * (dsf1 S N)) * (Real.exp ((dsf1 S N) * (S.L + 2)) * Real.exp (-((dsf1 S N) * S.dF y y'))) * Hh * (4 * CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N)) * √(∑ x, ∑ ν : Fin 4, nsq fun k => K ν k x))))) ∧ (√(∑ x, h x ^ 2 * ∑ μ : Fin 4, nsq fun k => Dfw 1 (cfgX X) μ (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k) x) ≤ SequenceAverages.a0 S ^ 2 * (8 * (3 * S.L * (Real.exp (2 * (dsf1 S N)) * (Real.exp ((dsf1 S N) * (S.L + 2)) * Real.exp (-((dsf1 S N) * S.dF y y'))) * Hh) * (4 * CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N)) * √(∑ x, ∑ ν : Fin 4, nsq fun k => K ν k x))))) ∧ (√(∑ x, h x ^ 2 * ∑ μ : Fin 4, nsq fun k => Dbw 1 (cfgX X) μ (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k) x) ≤ SequenceAverages.a0 S ^ 2 * (8 * (12 * S.L * (Real.exp (2 * (dsf1 S N)) * (Real.exp ((dsf1 S N) * (S.L + 2)) * Real.exp (-((dsf1 S N) * S.dF y y'))) * Hh) * (4 * CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N)) * √(∑ x, ∑ ν : Fin 4, nsq fun k => K ν k x))))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, Koₜ, Cₜ, Koₚₜ, Cₚₜ, _, _, _, hT⟩ := Gs_fw_dir ((L - 1) / 2) (by omega) G hGc hG hN
  obtain ⟨a, ha, hX⟩ := hA cₜ Koₜ Cₜ Koₚₜ Cₚₜ (by assumption)
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y'
  exact hT S hSh hMC.hRM2' hMC.hRM18 hMC.hRM11 hMC.hR1' hMC.hn hGG ΩD (H.toDir hwide) hwide (hγ ▸ hsmallT) hXc hαc hKαc hKαc' hε' hα512 hω hαZ hMC.hM hMC.hR hMC.hRMb hMC.hRMs4 hsmallT hT0 hMC.hRMθs hMC.hRMθc hMC.hRMc hMC.hRMa hMC.hRMq hMC.hRMq2 hMC.hRMs8 hMC.hRMc8 hMC.hRMd2 hMC.hRMds hMC.hRMp2 hMC.hRMps hMC.hRMsum hMC.hRMsum2 hMC.hRMss hMC.hR1 hMC.hRM2' hMC.hRMn hMC.hcutS (esf_pos S) hε1 hMC.hΘ (dsf1_pos S N) (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) hMC.hRMs₁ hMC.hRM1₁ hMC.hRMF hcD hc0 (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') 

set_option maxHeartbeats 6400000 in
/-- `Gs_holder_Dbw_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gs_holder_Dbw_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y' ∈ detB S.toDomSeq → ∀ {J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {F : ℝ}, 0 ≤ F → (∀ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → J k x = 0) → (∀ x, nsq (fun k => J k x) ≤ F ^ 2) → ∀ {β : ℝ}, 0 < β → β < 1 → ∀ (k0 ν : Fin 4), ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi → (∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) → (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) → Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (J + DsU S X 0) k0) x) ≤ SequenceAverages.a0 S * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Khb S N (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (16 * (S.L : ℝ) ^ 4 * (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) * (S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * F)))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, Koₜ, Cₜ, Koₚₜ, Cₚₜ, _, _, _, hT⟩ := Gs_holder_Dbw_dir ((L - 1) / 2) (by omega) G hGc hG hN
  obtain ⟨a, ha, hX⟩ := hA cₜ Koₜ Cₜ Koₚₜ Cₚₜ (by assumption)
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y'
  exact hT S hSh hMC.hRM2' hMC.hRM18 hMC.hRM11 hMC.hR1' hMC.hn hGG ΩD (H.toDir hwide) hwide (hγ ▸ hsmallT) hXc hαc hKαc hKαc' hε' hα512 hω hαZ hMC.hM hMC.hR hMC.hRMb hMC.hRMs4 hsmallT hT0 hMC.hRMθs hMC.hRMθc hMC.hRMc hMC.hRMa hMC.hRMq hMC.hRMq2 hMC.hRMs8 hMC.hRMc8 hMC.hRMd2 hMC.hRMds hMC.hRMp2 hMC.hRMps hMC.hRMsum hMC.hRMsum2 hMC.hRMss hMC.hR1 hMC.hRM2' hMC.hRMn hMC.hcutS (esf_pos S) hε1 hMC.hΘ (dsf1_pos S N) (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) hMC.hRMs₁ hMC.hRM1₁ hMC.hRMF hcD hc0 (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') 

set_option maxHeartbeats 6400000 in
/-- `Gs_holder_fw_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gs_holder_fw_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y' ∈ detB S.toDomSeq → ∀ {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {Γ : ℝ}, 0 ≤ Γ → (∀ ν k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → K ν k x = 0) → (∀ ν x, nsq (fun k => K ν k x) ≤ Γ ^ 2) → ∀ {β : ℝ}, 0 < β → β < 1 → ∀ (k0 : Fin 4), ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi → (∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) → (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) → Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k0 x) ≤ Ncb S * (SequenceAverages.a0 S ^ 2 * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Kv S N (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) β * (16 * (S.L : ℝ) ^ 3 * (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N)))) * (S.L : ℝ) ^ (S.toDomSeq).sc y * (Real.exp (7 / 8 * (dsf1 S N) * (8 * (S.L : ℝ) ^ 2 + S.L + 4)) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y'))) * (2 * Γ))))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, Koₜ, Cₜ, Koₚₜ, Cₚₜ, _, _, _, hT⟩ := Gs_holder_fw_dir ((L - 1) / 2) (by omega) G hGc hG hN
  obtain ⟨a, ha, hX⟩ := hA cₜ Koₜ Cₜ Koₚₜ Cₚₜ (by assumption)
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y'
  exact hT S hSh hMC.hRM2' hMC.hRM18 hMC.hRM11 hMC.hR1' hMC.hn hGG ΩD (H.toDir hwide) hwide (hγ ▸ hsmallT) hXc hαc hKαc hKαc' hε' hα512 hω hαZ hMC.hM hMC.hR hMC.hRMb hMC.hRMs4 hsmallT hT0 hMC.hRMθs hMC.hRMθc hMC.hRMc hMC.hRMa hMC.hRMq hMC.hRMq2 hMC.hRMs8 hMC.hRMc8 hMC.hRMd2 hMC.hRMds hMC.hRMp2 hMC.hRMps hMC.hRMsum hMC.hRMsum2 hMC.hRMss hMC.hR1 hMC.hRM2' hMC.hRMn hMC.hcutS (esf_pos S) hε1 hMC.hΘ (dsf1_pos S N) (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) hMC.hRMs₁ hMC.hRM1₁ hMC.hRMF hcD hc0 (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') 

set_option maxHeartbeats 6400000 in
/-- `Gs_holder_second_bw_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gs_holder_second_bw_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y' ∈ detB S.toDomSeq → ∀ {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {Γ Λm : ℝ}, 0 ≤ Γ → 0 ≤ Λm → (∀ μ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) → ∀ {β : ℝ}, 0 < β → β < 1 → (∀ μ k (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) → ∀ (k0 ν : Fin 4), ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi → (∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) → (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) → Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (0 + DsU S X K) k0) x) ≤ SequenceAverages.a0 S * ((2 + 8 * α₁ * (S.L : ℝ) ^ 2) * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Real.sqrt N * (K2g S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * (Λm + Γ)))))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, Koₜ, Cₜ, Koₚₜ, Cₚₜ, _, _, _, hT⟩ := Gs_holder_second_bw_dir ((L - 1) / 2) (by omega) G hGc hG hN
  obtain ⟨a, ha, hX⟩ := hA cₜ Koₜ Cₜ Koₚₜ Cₚₜ (by assumption)
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y'
  exact hT S hSh hMC.hRM2' hMC.hRM18 hMC.hRM11 hMC.hR1' hMC.hn hGG ΩD (H.toDir hwide) hwide (hγ ▸ hsmallT) hXc hαc hKαc hKαc' hε' hα512 hω hαZ hMC.hM hMC.hR hMC.hRMb hMC.hRMs4 hsmallT hT0 hMC.hRMθs hMC.hRMθc hMC.hRMc hMC.hRMa hMC.hRMq hMC.hRMq2 hMC.hRMs8 hMC.hRMc8 hMC.hRMd2 hMC.hRMds hMC.hRMp2 hMC.hRMps hMC.hRMsum hMC.hRMsum2 hMC.hRMss hMC.hR1 hMC.hRM2' hMC.hRMn hMC.hcutS (esf_pos S) hε1 hMC.hΘ (dsf1_pos S N) (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) hMC.hRMs₁ hMC.hRM1₁ hMC.hRMF hcD hc0 (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') 

set_option maxHeartbeats 6400000 in
/-- `Gs_holder_second_bwfw_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gs_holder_second_bwfw_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y' ∈ detB S.toDomSeq → ∀ {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {Γ Λm : ℝ}, 0 ≤ Γ → 0 ≤ Λm → (∀ μ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) → ∀ {β : ℝ}, 0 < β → β < 1 → (∀ μ k (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) → ∀ (k0 ν : Fin 4), ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi → (∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) → (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) → Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k0) x) ≤ NW S * (SequenceAverages.a0 S * ((2 + 8 * α₁ * (S.L : ℝ) ^ 2) * ((((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Real.sqrt N * (K2g S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (Real.exp (7 / 8 * (dsf1 S N) * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y'))) * (Lw S α₁ Γ Λm + 2 * Γ)))))))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, Koₜ, Cₜ, Koₚₜ, Cₚₜ, _, _, _, hT⟩ := Gs_holder_second_bwfw_dir ((L - 1) / 2) (by omega) G hGc hG hN
  obtain ⟨a, ha, hX⟩ := hA cₜ Koₜ Cₜ Koₚₜ Cₚₜ (by assumption)
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y'
  exact hT S hSh hMC.hRM2' hMC.hRM18 hMC.hRM11 hMC.hR1' hMC.hn hGG ΩD (H.toDir hwide) hwide (hγ ▸ hsmallT) hXc hαc hKαc hKαc' hε' hα512 hω hαZ hMC.hM hMC.hR hMC.hRMb hMC.hRMs4 hsmallT hT0 hMC.hRMθs hMC.hRMθc hMC.hRMc hMC.hRMa hMC.hRMq hMC.hRMq2 hMC.hRMs8 hMC.hRMc8 hMC.hRMd2 hMC.hRMds hMC.hRMp2 hMC.hRMps hMC.hRMsum hMC.hRMsum2 hMC.hRMss hMC.hR1 hMC.hRM2' hMC.hRMn hMC.hcutS (esf_pos S) hε1 hMC.hΘ (dsf1_pos S N) (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) hMC.hRMs₁ hMC.hRM1₁ hMC.hRMF hcD hc0 (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') 

set_option maxHeartbeats 6400000 in
/-- `Gs_holder_second_fw_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gs_holder_second_fw_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y' ∈ detB S.toDomSeq → ∀ {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {Γ Λm : ℝ}, 0 ≤ Γ → 0 ≤ Λm → (∀ μ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) → ∀ {β : ℝ}, 0 < β → β < 1 → (∀ μ k (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) → ∀ (k0 ν : Fin 4), ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi → (∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) → (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) → Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k0) x) ≤ NW S * (SequenceAverages.a0 S * ((((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Real.sqrt N * (K2g S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (Real.exp (7 / 8 * (dsf1 S N) * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y'))) * (Lw S α₁ Γ Λm + 2 * Γ))))))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, Koₜ, Cₜ, Koₚₜ, Cₚₜ, _, _, _, hT⟩ := Gs_holder_second_fw_dir ((L - 1) / 2) (by omega) G hGc hG hN
  obtain ⟨a, ha, hX⟩ := hA cₜ Koₜ Cₜ Koₚₜ Cₚₜ (by assumption)
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y'
  exact hT S hSh hMC.hRM2' hMC.hRM18 hMC.hRM11 hMC.hR1' hMC.hn hGG ΩD (H.toDir hwide) hwide (hγ ▸ hsmallT) hXc hαc hKαc hKαc' hε' hα512 hω hαZ hMC.hM hMC.hR hMC.hRMb hMC.hRMs4 hsmallT hT0 hMC.hRMθs hMC.hRMθc hMC.hRMc hMC.hRMa hMC.hRMq hMC.hRMq2 hMC.hRMs8 hMC.hRMc8 hMC.hRMd2 hMC.hRMds hMC.hRMp2 hMC.hRMps hMC.hRMsum hMC.hRMsum2 hMC.hRMss hMC.hR1 hMC.hRM2' hMC.hRMn hMC.hcutS (esf_pos S) hε1 hMC.hΘ (dsf1_pos S N) (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) hMC.hRMs₁ hMC.hRM1₁ hMC.hRMF hcD hc0 (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') 

set_option maxHeartbeats 6400000 in
/-- `Gs_holder_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gs_holder_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        (∀ {y y' : Site (SequenceAverages.N0 S)}, y' ∈ detB S.toDomSeq → ∀ {J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {F : ℝ}, 0 ≤ F → (∀ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → J k x = 0) → (∀ x, nsq (fun k => J k x) ≤ F ^ 2) → ∀ {β : ℝ}, 0 < β → β < 1 → ∀ (k0 ν : Fin 4), ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi → (∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) → (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) → Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (J + DsU S X 0) k0) x) ≤ SequenceAverages.a0 S * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Kh S N (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (16 * (S.L : ℝ) ^ 4 * (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) * (S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * F))))) ∧ (∀ {y y' : Site (SequenceAverages.N0 S)}, y' ∈ detB S.toDomSeq → ∀ {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {Γ : ℝ}, 0 ≤ Γ → (∀ μ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) → ∀ {β : ℝ}, 0 < β → β < 1 → ∀ (k0 : Fin 4), ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi → (∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) → (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) → Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (0 + DsU S X K) k0 x) ≤ SequenceAverages.a0 S ^ 2 * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Kv S N (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) β * (16 * (S.L : ℝ) ^ 3 * (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N)))) * (S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * Γ)))) ∧ (∀ {y y' : Site (SequenceAverages.N0 S)}, y' ∈ detB S.toDomSeq → ∀ {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {Γ Λm : ℝ}, 0 ≤ Γ → 0 ≤ Λm → (∀ μ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) → ∀ {β : ℝ}, 0 < β → β < 1 → (∀ μ k (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) → ∀ (k0 ν : Fin 4), ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi → (∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) → (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) → Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (0 + DsU S X K) k0) x) ≤ SequenceAverages.a0 S * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Real.sqrt N * (K2g S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * (Λm + Γ)))))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, Koₜ, Cₜ, Koₚₜ, Cₚₜ, _, _, _, hT⟩ := Gs_holder_dir ((L - 1) / 2) (by omega) G hGc hG hN
  obtain ⟨a, ha, hX⟩ := hA cₜ Koₜ Cₜ Koₚₜ Cₚₜ (by assumption)
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  skip
  exact hT S hSh hMC.hRM2' hMC.hRM18 hMC.hRM11 hMC.hR1' hMC.hn hGG ΩD (H.toDir hwide) hwide (hγ ▸ hsmallT) hXc hαc hKαc hKαc' hε' hα512 hω hαZ hMC.hM hMC.hR hMC.hRMb hMC.hRMs4 hsmallT hT0 hMC.hRMθs hMC.hRMθc hMC.hRMc hMC.hRMa hMC.hRMq hMC.hRMq2 hMC.hRMs8 hMC.hRMc8 hMC.hRMd2 hMC.hRMds hMC.hRMp2 hMC.hRMps hMC.hRMsum hMC.hRMsum2 hMC.hRMss hMC.hR1 hMC.hRM2' hMC.hRMn hMC.hcutS (esf_pos S) hε1 hMC.hΘ (dsf1_pos S N) (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) hMC.hRMs₁ hMC.hRM1₁ hMC.hRMF hcD hc0 (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') 

set_option maxHeartbeats 6400000 in
/-- `Gs_interchange_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gs_interchange_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        (∀ {y y' z : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y → ∀ {J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {F : ℝ}, 0 ≤ F → (∀ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → J k x = 0) → (∀ x, nsq (fun k => J k x) ≤ F ^ 2) → ∀ ν : Fin 4, √(nsq fun k => Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (J + DsU S X 0) k) z) ≤ SequenceAverages.a0 S * (2 * S.L * Real.exp (7 / 8 * (dsf1 S N) * (S.L + 4)) * Cg S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * ((S.L : ℝ) ^ (S.toDomSeq).sc y * F))) ∧ (∀ {y y' z : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y → ∀ {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {Γ : ℝ}, 0 ≤ Γ → (∀ ν k x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → K ν k x = 0) → (∀ ν x, nsq (fun k => K ν k x) ≤ Γ ^ 2) → √(nsq fun k => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) x) k z) ≤ SequenceAverages.a0 S ^ 2 * (8 * Real.exp (7 / 8 * (dsf1 S N) * (S.L + 2)) * Cv S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * ((S.L : ℝ) ^ (S.toDomSeq).sc y * Γ))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, Koₜ, Cₜ, Koₚₜ, Cₚₜ, _, _, _, hT⟩ := Gs_interchange_dir ((L - 1) / 2) (by omega) G hGc hG hN
  obtain ⟨a, ha, hX⟩ := hA cₜ Koₜ Cₜ Koₚₜ Cₚₜ (by assumption)
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  skip
  exact hT S hSh hMC.hRM2' hMC.hRM18 hMC.hRM11 hMC.hR1' hMC.hn hGG ΩD (H.toDir hwide) hwide (hγ ▸ hsmallT) hXc hαc hKαc hKαc' hε' hα512 hω hαZ hMC.hM hMC.hR hMC.hRMb hMC.hRMs4 hsmallT hT0 hMC.hRMθs hMC.hRMθc hMC.hRMc hMC.hRMa hMC.hRMq hMC.hRMq2 hMC.hRMs8 hMC.hRMc8 hMC.hRMd2 hMC.hRMds hMC.hRMp2 hMC.hRMps hMC.hRMsum hMC.hRMsum2 hMC.hRMss hMC.hR1 hMC.hRM2' hMC.hRMn hMC.hcutS (esf_pos S) hε1 hMC.hΘ (dsf1_pos S N) (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) hMC.hRMs₁ hMC.hRM1₁ hMC.hRMF hcD hc0 (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') 

set_option maxHeartbeats 6400000 in
/-- `Gs_l2_bw_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gs_l2_bw_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → ∀ {J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)}, (∀ k x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → J k x = 0) → (∀ μ k x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → K μ k x = 0) → ∀ {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) → (∀ x, |h x| ≤ Hh) → √(∑ x, h x ^ 2 * ∑ ν : Fin 4, nsq fun k => Dbw 1 (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (J + DsU S X K) k) x) ≤ SequenceAverages.a0 S ^ 2 * (12 * S.L * (Real.exp (2 * (dsf1 S N)) * Real.exp (-((dsf1 S N) * S.dF y y')) * Hh) * (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N)) * Real.exp (2 * (dsf1 S N)) * ((S.L : ℝ) ^ (S.toDomSeq).sc y' * √(∑ x, nsq fun k => J k x) + √(∑ x, ∑ μ : Fin 4, nsq fun k => K μ k x)))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, Koₜ, Cₜ, Koₚₜ, Cₚₜ, _, _, _, hT⟩ := Gs_l2_bw_dir ((L - 1) / 2) (by omega) G hGc hG hN
  obtain ⟨a, ha, hX⟩ := hA cₜ Koₜ Cₜ Koₚₜ Cₚₜ (by assumption)
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y'
  exact hT S hSh hMC.hRM2' hMC.hRM18 hMC.hRM11 hMC.hR1' hMC.hn hGG ΩD (H.toDir hwide) hwide (hγ ▸ hsmallT) hXc hαc hKαc hKαc' hε' hα512 hω hαZ hMC.hM hMC.hR hMC.hRMb hMC.hRMs4 hsmallT hT0 hMC.hRMθs hMC.hRMθc hMC.hRMc hMC.hRMa hMC.hRMq hMC.hRMq2 hMC.hRMs8 hMC.hRMc8 hMC.hRMd2 hMC.hRMds hMC.hRMp2 hMC.hRMps hMC.hRMsum hMC.hRMsum2 hMC.hRMss hMC.hR1 hMC.hRM2' hMC.hRMn hMC.hcutS (esf_pos S) hε1 hMC.hΘ (dsf1_pos S N) (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) hMC.hRMs₁ hMC.hRM1₁ hMC.hRMF hcD hc0 (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') 

set_option maxHeartbeats 6400000 in
/-- `Gs_l2_dual_bwfw_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gs_l2_dual_bwfw_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → ∀ {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) → (∀ x, |h x| ≤ Hh) → ∀ {K : Fin 4 → Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)}, (∀ κ ν μ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → K κ ν μ x = 0) → √(∑ x, h x ^ 2 * nsq fun μ => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => ∑ κ : Fin 4, ∑ ν : Fin 4, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (K κ ν μ))) μ x) ≤ Hh * (K2Lb S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun μ => K κ ν μ x)) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, Koₜ, Cₜ, Koₚₜ, Cₚₜ, _, _, _, hT⟩ := Gs_l2_dual_bwfw_dir ((L - 1) / 2) (by omega) G hGc hG hN
  obtain ⟨a, ha, hX⟩ := hA cₜ Koₜ Cₜ Koₚₜ Cₚₜ (by assumption)
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y'
  exact hT S hSh hMC.hRM2' hMC.hRM18 hMC.hRM11 hMC.hR1' hMC.hn hGG ΩD (H.toDir hwide) hwide (hγ ▸ hsmallT) hXc hαc hKαc hKαc' hε' hα512 hω hαZ hMC.hM hMC.hR hMC.hRMb hMC.hRMs4 hsmallT hT0 hMC.hRMθs hMC.hRMθc hMC.hRMc hMC.hRMa hMC.hRMq hMC.hRMq2 hMC.hRMs8 hMC.hRMc8 hMC.hRMd2 hMC.hRMds hMC.hRMp2 hMC.hRMps hMC.hRMsum hMC.hRMsum2 hMC.hRMss hMC.hR1 hMC.hRM2' hMC.hRMn hMC.hcutS (esf_pos S) hε1 hMC.hΘ (dsf1_pos S N) (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) hMC.hRMs₁ hMC.hRM1₁ hMC.hRMF hcD hc0 (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') 

set_option maxHeartbeats 6400000 in
/-- `Gs_l2_dual_fwbw_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gs_l2_dual_fwbw_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → ∀ {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) → (∀ x, |h x| ≤ Hh) → ∀ {K : Fin 4 → Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)}, (∀ κ ν μ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → K κ ν μ x = 0) → √(∑ x, h x ^ 2 * nsq fun μ => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => ∑ κ : Fin 4, ∑ ν : Fin 4, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (K κ ν μ))) μ x) ≤ Hh * (K2Lb S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun μ => K κ ν μ x)) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, Koₜ, Cₜ, Koₚₜ, Cₚₜ, _, _, _, hT⟩ := Gs_l2_dual_fwbw_dir ((L - 1) / 2) (by omega) G hGc hG hN
  obtain ⟨a, ha, hX⟩ := hA cₜ Koₜ Cₜ Koₚₜ Cₚₜ (by assumption)
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y'
  exact hT S hSh hMC.hRM2' hMC.hRM18 hMC.hRM11 hMC.hR1' hMC.hn hGG ΩD (H.toDir hwide) hwide (hγ ▸ hsmallT) hXc hαc hKαc hKαc' hε' hα512 hω hαZ hMC.hM hMC.hR hMC.hRMb hMC.hRMs4 hsmallT hT0 hMC.hRMθs hMC.hRMθc hMC.hRMc hMC.hRMa hMC.hRMq hMC.hRMq2 hMC.hRMs8 hMC.hRMc8 hMC.hRMd2 hMC.hRMds hMC.hRMp2 hMC.hRMps hMC.hRMsum hMC.hRMsum2 hMC.hRMss hMC.hR1 hMC.hRM2' hMC.hRMn hMC.hcutS (esf_pos S) hε1 hMC.hΘ (dsf1_pos S N) (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) hMC.hRMs₁ hMC.hRM1₁ hMC.hRMF hcD hc0 (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') 

set_option maxHeartbeats 6400000 in
/-- `Gs_l2_dual_fwfw_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gs_l2_dual_fwfw_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → ∀ {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) → (∀ x, |h x| ≤ Hh) → ∀ {K : Fin 4 → Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)}, (∀ κ ν μ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → K κ ν μ x = 0) → √(∑ x, h x ^ 2 * nsq fun μ => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => ∑ κ : Fin 4, ∑ ν : Fin 4, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (K κ ν μ))) μ x) ≤ Hh * (K2Lb S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun μ => K κ ν μ x)) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, Koₜ, Cₜ, Koₚₜ, Cₚₜ, _, _, _, hT⟩ := Gs_l2_dual_fwfw_dir ((L - 1) / 2) (by omega) G hGc hG hN
  obtain ⟨a, ha, hX⟩ := hA cₜ Koₜ Cₜ Koₚₜ Cₚₜ (by assumption)
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y'
  exact hT S hSh hMC.hRM2' hMC.hRM18 hMC.hRM11 hMC.hR1' hMC.hn hGG ΩD (H.toDir hwide) hwide (hγ ▸ hsmallT) hXc hαc hKαc hKαc' hε' hα512 hω hαZ hMC.hM hMC.hR hMC.hRMb hMC.hRMs4 hsmallT hT0 hMC.hRMθs hMC.hRMθc hMC.hRMc hMC.hRMa hMC.hRMq hMC.hRMq2 hMC.hRMs8 hMC.hRMc8 hMC.hRMd2 hMC.hRMds hMC.hRMp2 hMC.hRMps hMC.hRMsum hMC.hRMsum2 hMC.hRMss hMC.hR1 hMC.hRM2' hMC.hRMn hMC.hcutS (esf_pos S) hε1 hMC.hΘ (dsf1_pos S N) (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) hMC.hRMs₁ hMC.hRM1₁ hMC.hRMF hcD hc0 (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') 

set_option maxHeartbeats 6400000 in
/-- `Gs_l2_dual_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gs_l2_dual_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → ∀ {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) → (∀ x, |h x| ≤ Hh) → ∀ {K : Fin 4 → Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)}, (∀ κ ν μ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → K κ ν μ x = 0) → √(∑ x, h x ^ 2 * nsq fun μ => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => ∑ κ : Fin 4, ∑ ν : Fin 4, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (K κ ν μ))) μ x) ≤ Hh * (K2L S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun μ => K κ ν μ x)) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, Koₜ, Cₜ, Koₚₜ, Cₚₜ, _, _, _, hT⟩ := Gs_l2_dual_dir ((L - 1) / 2) (by omega) G hGc hG hN
  obtain ⟨a, ha, hX⟩ := hA cₜ Koₜ Cₜ Koₚₜ Cₚₜ (by assumption)
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y'
  exact hT S hSh hMC.hRM2' hMC.hRM18 hMC.hRM11 hMC.hR1' hMC.hn hGG ΩD (H.toDir hwide) hwide (hγ ▸ hsmallT) hXc hαc hKαc hKαc' hε' hα512 hω hαZ hMC.hM hMC.hR hMC.hRMb hMC.hRMs4 hsmallT hT0 hMC.hRMθs hMC.hRMθc hMC.hRMc hMC.hRMa hMC.hRMq hMC.hRMq2 hMC.hRMs8 hMC.hRMc8 hMC.hRMd2 hMC.hRMds hMC.hRMp2 hMC.hRMps hMC.hRMsum hMC.hRMsum2 hMC.hRMss hMC.hR1 hMC.hRM2' hMC.hRMn hMC.hcutS (esf_pos S) hε1 hMC.hΘ (dsf1_pos S N) (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) hMC.hRMs₁ hMC.hRM1₁ hMC.hRMF hcD hc0 (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') 

set_option maxHeartbeats 6400000 in
/-- `Gs_l2_second_bw_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gs_l2_second_bw_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → ∀ {J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)}, (∀ k x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → J k x = 0) → ∀ {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) → (∀ x, |h x| ≤ Hh) → (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (J + DsU S X 0) k)) x) ≤ Hh * (K2Lb S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * √(∑ x, nsq fun k => J k x))) ∧ (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (J + DsU S X 0) k)) x) ≤ Hh * (K2Lb S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * √(∑ x, nsq fun k => J k x))) ∧ (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (J + DsU S X 0) k)) x) ≤ Hh * (K2Lb S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * √(∑ x, nsq fun k => J k x))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, Koₜ, Cₜ, Koₚₜ, Cₚₜ, _, _, _, hT⟩ := Gs_l2_second_bw_dir ((L - 1) / 2) (by omega) G hGc hG hN
  obtain ⟨a, ha, hX⟩ := hA cₜ Koₜ Cₜ Koₚₜ Cₚₜ (by assumption)
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y'
  exact hT S hSh hMC.hRM2' hMC.hRM18 hMC.hRM11 hMC.hR1' hMC.hn hGG ΩD (H.toDir hwide) hwide (hγ ▸ hsmallT) hXc hαc hKαc hKαc' hε' hα512 hω hαZ hMC.hM hMC.hR hMC.hRMb hMC.hRMs4 hsmallT hT0 hMC.hRMθs hMC.hRMθc hMC.hRMc hMC.hRMa hMC.hRMq hMC.hRMq2 hMC.hRMs8 hMC.hRMc8 hMC.hRMd2 hMC.hRMds hMC.hRMp2 hMC.hRMps hMC.hRMsum hMC.hRMsum2 hMC.hRMss hMC.hR1 hMC.hRM2' hMC.hRMn hMC.hcutS (esf_pos S) hε1 hMC.hΘ (dsf1_pos S N) (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) hMC.hRMs₁ hMC.hRM1₁ hMC.hRMF hcD hc0 (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') 

set_option maxHeartbeats 6400000 in
/-- `Gs_l2_second_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gs_l2_second_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → ∀ {J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)}, (∀ k x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → J k x = 0) → ∀ {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) → (∀ x, |h x| ≤ Hh) → √(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (J + DsU S X 0) k)) x) ≤ Hh * (K2L S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * √(∑ x, nsq fun k => J k x)) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, Koₜ, Cₜ, Koₚₜ, Cₚₜ, _, _, _, hT⟩ := Gs_l2_second_dir ((L - 1) / 2) (by omega) G hGc hG hN
  obtain ⟨a, ha, hX⟩ := hA cₜ Koₜ Cₜ Koₚₜ Cₚₜ (by assumption)
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y'
  exact hT S hSh hMC.hRM2' hMC.hRM18 hMC.hRM11 hMC.hR1' hMC.hn hGG ΩD (H.toDir hwide) hwide (hγ ▸ hsmallT) hXc hαc hKαc hKαc' hε' hα512 hω hαZ hMC.hM hMC.hR hMC.hRMb hMC.hRMs4 hsmallT hT0 hMC.hRMθs hMC.hRMθc hMC.hRMc hMC.hRMa hMC.hRMq hMC.hRMq2 hMC.hRMs8 hMC.hRMc8 hMC.hRMd2 hMC.hRMds hMC.hRMp2 hMC.hRMps hMC.hRMsum hMC.hRMsum2 hMC.hRMss hMC.hR1 hMC.hRM2' hMC.hRMn hMC.hcutS (esf_pos S) hε1 hMC.hΘ (dsf1_pos S N) (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) hMC.hRMs₁ hMC.hRM1₁ hMC.hRMF hcD hc0 (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') 

set_option maxHeartbeats 6400000 in
/-- `Gs_l2_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gs_l2_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → ∀ {J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)}, (∀ k x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → J k x = 0) → (∀ μ k x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → K μ k x = 0) → ∀ {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) → (∀ x, |h x| ≤ Hh) → √(∑ x, h x ^ 2 * nsq fun k => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (J + DsU S X K) k x) ≤ SequenceAverages.a0 S ^ 2 * ((S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (2 * (dsf1 S N)) * Real.exp (-((dsf1 S N) * S.dF y y')) * Hh * (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N)) * Real.exp (2 * (dsf1 S N)) * ((S.L : ℝ) ^ (S.toDomSeq).sc y' * √(∑ x, nsq fun k => J k x) + √(∑ x, ∑ μ : Fin 4, nsq fun k => K μ k x)))) ∧ √(∑ x, h x ^ 2 * ∑ ν : Fin 4, nsq fun k => Dfw 1 (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (J + DsU S X K) k) x) ≤ SequenceAverages.a0 S ^ 2 * (3 * S.L * (Real.exp (2 * (dsf1 S N)) * Real.exp (-((dsf1 S N) * S.dF y y')) * Hh) * (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N)) * Real.exp (2 * (dsf1 S N)) * ((S.L : ℝ) ^ (S.toDomSeq).sc y' * √(∑ x, nsq fun k => J k x) + √(∑ x, ∑ μ : Fin 4, nsq fun k => K μ k x)))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, Koₜ, Cₜ, Koₚₜ, Cₚₜ, _, _, _, hT⟩ := Gs_l2_dir ((L - 1) / 2) (by omega) G hGc hG hN
  obtain ⟨a, ha, hX⟩ := hA cₜ Koₜ Cₜ Koₚₜ Cₚₜ (by assumption)
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y'
  exact hT S hSh hMC.hRM2' hMC.hRM18 hMC.hRM11 hMC.hR1' hMC.hn hGG ΩD (H.toDir hwide) hwide (hγ ▸ hsmallT) hXc hαc hKαc hKαc' hε' hα512 hω hαZ hMC.hM hMC.hR hMC.hRMb hMC.hRMs4 hsmallT hT0 hMC.hRMθs hMC.hRMθc hMC.hRMc hMC.hRMa hMC.hRMq hMC.hRMq2 hMC.hRMs8 hMC.hRMc8 hMC.hRMd2 hMC.hRMds hMC.hRMp2 hMC.hRMps hMC.hRMsum hMC.hRMsum2 hMC.hRMss hMC.hR1 hMC.hRM2' hMC.hRMn hMC.hcutS (esf_pos S) hε1 hMC.hΘ (dsf1_pos S N) (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) hMC.hRMs₁ hMC.hRM1₁ hMC.hRMF hcD hc0 (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') 

set_option maxHeartbeats 6400000 in
/-- `Gs_lap_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gs_lap_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' z : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y → z ∈ ΩDm S ΩD → ∀ {J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {F : ℝ}, 0 ≤ F → (∀ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → J k x = 0) → (∀ x, nsq (fun k => J k x) ≤ F ^ 2) → √(nsq fun k => Lap (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (J + DsU S X 0) k) z) ≤ CDel S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N)) + 81 * CZ N * α₁ * (S.L : ℝ) ^ 4 + 6912 * N * (S.L : ℝ) ^ 2) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * (F + ((S.L : ℝ) ^ (S.toDomSeq).sc y)⁻¹ * 0) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, Koₜ, Cₜ, Koₚₜ, Cₚₜ, Koₚₚₜ, Cₚₚₜ, _, _, _, hT⟩ := Gs_lap_dir ((L - 1) / 2) (by omega) G hGc hG hN
  obtain ⟨a₁, ha₁, hX₁⟩ := hA cₜ Koₜ Cₜ Koₚₜ Cₚₜ (by assumption)
  obtain ⟨a₂, ha₂, hX₂⟩ := hA cₜ Koₜ Cₜ Koₚₚₜ Cₚₚₜ (by assumption)
  refine ⟨m0, hm0, min a₁ a₂, lt_min ha₁ ha₂, KoW, CW', Koₜ, Cₜ, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa₁⟩ := hX₁ S hS hm hR
  obtain ⟨-, hXa₂⟩ := hX₂ S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa₁ X α₁ hXr hα0 (hαa.trans (min_le_left _ _))
  obtain ⟨-, -, -, hKαc₂, hε₂, -⟩ := hXa₂ X α₁ hXr hα0 (hαa.trans (min_le_right _ _))
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y' z
  exact hT S hSh hMC.hRM2' hMC.hRM18 hMC.hRM11 hMC.hR1' hMC.hn hGG ΩD (H.toDir hwide) hwide (hγ ▸ hsmallT) hXc hαc hKαc hKαc' hε' hα512 hω hαZ hMC.hM hMC.hR hMC.hRMb hMC.hRMs4 hsmallT hT0 hMC.hRMθs hMC.hRMθc hMC.hRMc hMC.hRMa hMC.hRMq hMC.hRMq2 hMC.hRMs8 hMC.hRMc8 hMC.hRMd2 hMC.hRMds hMC.hRMp2 hMC.hRMps hMC.hRMsum hMC.hRMsum2 hMC.hRMss hMC.hR1 hMC.hRM2' hMC.hRMn hMC.hcutS (esf_pos S) hε1 hMC.hΘ (dsf1_pos S N) (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) hMC.hRMs₁ hMC.hRM1₁ hMC.hRMF hcD hc0 hKαc₂ hε₂ (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') 

set_option maxHeartbeats 6400000 in
/-- `Gs_second_bw_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gs_second_bw_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' z : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y → ∀ {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {Γ Λm β : ℝ}, 0 ≤ Γ → 0 ≤ Λm → 0 < β → β ≤ 1 / 2 → (∀ μ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) → (∀ μ k (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) → ∀ ν : Fin 4, √(nsq fun k => Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (0 + DsU S X K) k) z) ≤ 2 * Real.exp (7 / 8 * (dsf1 S N) * (S.L + 4)) * (SequenceAverages.a0 S * (SFBHyp.C2nd S N 4 (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (Λm + Γ))) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, Koₜ, Cₜ, Koₚₜ, Cₚₜ, _, _, _, hT⟩ := Gs_second_bw_dir ((L - 1) / 2) (by omega) G hGc hG hN
  obtain ⟨a, ha, hX⟩ := hA cₜ Koₜ Cₜ Koₚₜ Cₚₜ (by assumption)
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y' z
  exact hT S hSh hMC.hRM2' hMC.hRM18 hMC.hRM11 hMC.hR1' hMC.hn hGG ΩD (H.toDir hwide) hwide (hγ ▸ hsmallT) hXc hαc hKαc hKαc' hε' hα512 hω hαZ hMC.hM hMC.hR hMC.hRMb hMC.hRMs4 hsmallT hT0 hMC.hRMθs hMC.hRMθc hMC.hRMc hMC.hRMa hMC.hRMq hMC.hRMq2 hMC.hRMs8 hMC.hRMc8 hMC.hRMd2 hMC.hRMds hMC.hRMp2 hMC.hRMps hMC.hRMsum hMC.hRMsum2 hMC.hRMss hMC.hR1 hMC.hRM2' hMC.hRMn hMC.hcutS (esf_pos S) hε1 hMC.hΘ (dsf1_pos S N) (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) hMC.hRMs₁ hMC.hRM1₁ hMC.hRMF hcD hc0 (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') 

set_option maxHeartbeats 6400000 in
/-- `Gs_second_bwfw_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gs_second_bwfw_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' z : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y → ∀ {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {Γ Λm β : ℝ}, 0 ≤ Γ → 0 ≤ Λm → 0 < β → β ≤ 1 / 2 → (∀ μ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) → (∀ μ k (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) → ∀ ν : Fin 4, √(nsq fun k => Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k) z) ≤ 2 * Real.exp (7 / 8 * (dsf1 S N) * (S.L + 4)) * (NW S * (SequenceAverages.a0 S * (SFBHyp.C2nd S N 4 (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * Real.exp (7 / 8 * (dsf1 S N) * (16 * (S.L : ℝ) ^ 2 + S.L)) * (Lw S α₁ Γ Λm + 2 * Γ)))) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, Koₜ, Cₜ, Koₚₜ, Cₚₜ, _, _, _, hT⟩ := Gs_second_bwfw_dir ((L - 1) / 2) (by omega) G hGc hG hN
  obtain ⟨a, ha, hX⟩ := hA cₜ Koₜ Cₜ Koₚₜ Cₚₜ (by assumption)
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y' z
  exact hT S hSh hMC.hRM2' hMC.hRM18 hMC.hRM11 hMC.hR1' hMC.hn hGG ΩD (H.toDir hwide) hwide (hγ ▸ hsmallT) hXc hαc hKαc hKαc' hε' hα512 hω hαZ hMC.hM hMC.hR hMC.hRMb hMC.hRMs4 hsmallT hT0 hMC.hRMθs hMC.hRMθc hMC.hRMc hMC.hRMa hMC.hRMq hMC.hRMq2 hMC.hRMs8 hMC.hRMc8 hMC.hRMd2 hMC.hRMds hMC.hRMp2 hMC.hRMps hMC.hRMsum hMC.hRMsum2 hMC.hRMss hMC.hR1 hMC.hRM2' hMC.hRMn hMC.hcutS (esf_pos S) hε1 hMC.hΘ (dsf1_pos S N) (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) hMC.hRMs₁ hMC.hRM1₁ hMC.hRMF hcD hc0 (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') 

set_option maxHeartbeats 6400000 in
/-- `Gs_second_fw_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Gs_second_fw_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ {y y' z : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y → ∀ {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {Γ Λm β : ℝ}, 0 ≤ Γ → 0 ≤ Λm → 0 < β → β ≤ 1 / 2 → (∀ μ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) → (∀ μ k (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) → ∀ ν : Fin 4, √(nsq fun k => Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k) z) ≤ NW S * (SequenceAverages.a0 S * (SFBHyp.C2nd S N 4 (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (Real.exp (7 / 8 * (dsf1 S N) * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y'))) * (Lw S α₁ Γ Λm + 2 * Γ))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, Koₜ, Cₜ, Koₚₜ, Cₚₜ, _, _, _, hT⟩ := Gs_second_fw_dir ((L - 1) / 2) (by omega) G hGc hG hN
  obtain ⟨a, ha, hX⟩ := hA cₜ Koₜ Cₜ Koₚₜ Cₚₜ (by assumption)
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro y y' z
  exact hT S hSh hMC.hRM2' hMC.hRM18 hMC.hRM11 hMC.hR1' hMC.hn hGG ΩD (H.toDir hwide) hwide (hγ ▸ hsmallT) hXc hαc hKαc hKαc' hε' hα512 hω hαZ hMC.hM hMC.hR hMC.hRMb hMC.hRMs4 hsmallT hT0 hMC.hRMθs hMC.hRMθc hMC.hRMc hMC.hRMa hMC.hRMq hMC.hRMq2 hMC.hRMs8 hMC.hRMc8 hMC.hRMd2 hMC.hRMds hMC.hRMp2 hMC.hRMps hMC.hRMsum hMC.hRMsum2 hMC.hRMss hMC.hR1 hMC.hRM2' hMC.hRMn hMC.hcutS (esf_pos S) hε1 hMC.hΘ (dsf1_pos S N) (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) hMC.hRMs₁ hMC.hRM1₁ hMC.hRMF hcD hc0 (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') 

set_option maxHeartbeats 6400000 in
/-- `Mop_pos_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Mop_pos_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ (hXr : ∀ μ x, X μ x ∈ G.lie) (μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ), (∀ b, μ b ∈ G.lie) → piB S hG ΩD μ = μ → μ ≠ 0 → (SequenceIndex.pairB S N (Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD) (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X)) (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X)) μ) μ).im = 0 ∧ 0 < (SequenceIndex.pairB S N (Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD) (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X)) (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X)) μ) μ).re := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Mop_pos_dir ((L - 1) / 2) (by omega) G hGc hN hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro hXr μ
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hXr hαc μ

set_option maxHeartbeats 6400000 in
/-- `PR_analyticAt_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem PR_analyticAt_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        (∀ (μ : SequenceIndex.BPt S → (Matrix (Fin N) (Fin N) ℂ)) b, AnalyticAt ℂ (fun X' => CompressedInverse.cinv (piB S hG ΩD) (Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX X') 1 ΩD) (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX X')) (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX X'))) μ b) X) ∧ (∀ (f : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)) z, AnalyticAt ℂ (fun X' => PsD S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX X') 1 ΩD f z) X) ∧ (∀ (f : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)) z, AnalyticAt ℂ (fun X' => RsD S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX X') 1 ΩD f z) X) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := PR_analyticAt_dir ((L - 1) / 2) (by omega) G hGc hN hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  skip
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hXc hαc 

set_option maxHeartbeats 6400000 in
/-- `Ps_Dstar_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Ps_Dstar_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ (ν : Fin 4) (h : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (x : Site (SequenceAverages.N0 S)), hs (PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) h) x) ≤ (SequenceAverages.a0 S)⁻¹ * (ScalarHyp.CPg S N (dsf0 S) α₁ * ∑ x', ((S.L : ℝ) ^ (S.toDomSeq).sc (bc S.toDomSeq x'))⁻¹ * ((S.L : ℝ) ^ (4 * (S.toDomSeq).sc (bc S.toDomSeq x')))⁻¹ * Real.exp (-(7 / 32 * thetaB S N (dsf0 S) * S.dF (bc S.toDomSeq x) (bc S.toDomSeq x'))) * ∑ ν : Fin 4, hs (h ν x')) ∧ hs (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) h)) x) ≤ ((SequenceAverages.a0 S) ^ 2)⁻¹ * (ScalarHyp.CPg S N (dsf0 S) α₁ * ((S.L : ℝ) ^ (S.toDomSeq).sc (bc S.toDomSeq x))⁻¹ * ∑ x', ((S.L : ℝ) ^ (S.toDomSeq).sc (bc S.toDomSeq x'))⁻¹ * ((S.L : ℝ) ^ (4 * (S.toDomSeq).sc (bc S.toDomSeq x')))⁻¹ * Real.exp (-(7 / 32 * thetaB S N (dsf0 S) * S.dF (bc S.toDomSeq x) (bc S.toDomSeq x'))) * ∑ μ : Fin 4, hs (h μ x')) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Ps_Dstar_dir ((L - 1) / 2) (by omega) G hGc hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro ν h x
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hMC.hRMθs hMC.hRMθc hXc hαc ν h x

set_option maxHeartbeats 6400000 in
/-- `Ps_gradient_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Ps_gradient_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ (ν : Fin 4) (f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (x : Site (SequenceAverages.N0 S)), hs (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD f) x) ≤ (SequenceAverages.a0 S)⁻¹ * (ScalarHyp.CPg S N (dsf0 S) α₁ * ((S.L : ℝ) ^ (S.toDomSeq).sc (bc S.toDomSeq x))⁻¹ * ∑ x', ((S.L : ℝ) ^ (4 * (S.toDomSeq).sc (bc S.toDomSeq x')))⁻¹ * Real.exp (-(7 / 32 * thetaB S N (dsf0 S) * S.dF (bc S.toDomSeq x) (bc S.toDomSeq x'))) * hs (f x')) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Ps_gradient_dir ((L - 1) / 2) (by omega) G hGc hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro ν f x
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hMC.hRMθs hMC.hRMθc hXc hαc ν f x

set_option maxHeartbeats 6400000 in
/-- `Ps_kernel_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem Ps_kernel_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ (f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (x : Site (SequenceAverages.N0 S)), hs (PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD f x) ≤ CPk S N (dsf0 S) * ∑ x', ((S.L : ℝ) ^ (4 * (S.toDomSeq).sc (bc S.toDomSeq x')))⁻¹ * Real.exp (-(7 / 32 * thetaB S N (dsf0 S) * S.dF (bc S.toDomSeq x) (bc S.toDomSeq x'))) * hs (f x') := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := Ps_kernel_dir ((L - 1) / 2) (by omega) G hGc hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro f x
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hwide hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hMC.hRMθs hMC.hRMθc hXc hαc f x

set_option maxHeartbeats 6400000 in
/-- `TU_pos_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem TU_pos_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        IsUnit (ckern (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X))) ∧ ((∀ μ x, X μ x ∈ G.lie) → ∀ J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ), (∀ μ x, J μ x ∈ G.lie) → J ≠ 0 → (pair1V S J (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X) J)).im = 0 ∧ 0 < (pair1V S J (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X) J)).re) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, Koₜ, Cₜ, Koₚₜ, Cₚₜ, _, _, _, hT⟩ := TU_pos_dir ((L - 1) / 2) (by omega) G hGc hG hN
  obtain ⟨a, ha, hX⟩ := hA cₜ Koₜ Cₜ Koₚₜ Cₚₜ (by assumption)
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  skip
  exact hT S hSh hMC.hRM2' hMC.hRM18 hMC.hRM11 hMC.hR1' hMC.hn hGG ΩD (H.toDir hwide) hwide (hγ ▸ hsmallT) hXc hαc hKαc hKαc' hε' hα512 hω hαZ hMC.hM hMC.hR hMC.hRMb hMC.hRMs4 hsmallT hT0 hMC.hRMθs hMC.hRMθc hMC.hRMc hMC.hRMa hMC.hRMq hMC.hRMq2 hMC.hRMs8 hMC.hRMc8 hMC.hRMd2 hMC.hRMds hMC.hRMp2 hMC.hRMps hMC.hRMsum hMC.hRMsum2 hMC.hRMss hMC.hR1 hMC.hRM2' hMC.hRMn hMC.hcutS (esf_pos S) hε1 hMC.hΘ (dsf1_pos S N) (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) hMC.hRMs₁ hMC.hRM1₁ hMC.hRMF hcD hc0 

open scoped Classical in
set_option maxHeartbeats 6400000 in
/-- `blockInv_kernel_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem blockInv_kernel_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        ∀ (b b' : SequenceIndex.BPt S) (Z : Matrix (Fin N) (Fin N) ℂ), hs (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD) (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X)) (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X))) (Pi.single b' Z) b) ≤ ((SequenceAverages.a0 S) ^ 4)⁻¹ * ((((S.L : ℝ) ^ (4 * (S.toDomSeq).sc (ptOfBP S b))) : ℝ)⁻¹ * (2 / ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 * Real.exp (-(min (1 / 64 * (dsf0 S)) (min (1 / 4 * (dsf0 S) / 2) (((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 * (1 / 4 * (dsf0 S)) / (6 * (kappaB S N (dsf0 S) + 1) * ((S.toContSeq).c1 (1 / 2) (1 / 8 * (dsf0 S)) + 1))))) * S.dF (ptOfBP S b) (ptOfBP S b')) * hs Z)) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := blockInv_kernel_dir ((L - 1) / 2) (by omega) G hGc hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro b b' Z
  exact hT S hSh hMC.hRM2' hMC.hn hGG ΩD (H.toDir hwide) hMC.hRMb hMC.hRMs4 (hγ ▸ hsmallT) hXc hαc b b' Z

set_option maxHeartbeats 6400000 in
/-- `ops_exist_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem ops_exist_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ ΩD : Set (Site (SequenceAverages.N0 S)), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        IsUnit (ckern (SequenceOperators.piF0 hG ΩD) (SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1)) ∧ IsUnit (CompressedInverse.ckern (piB S hG ΩD) (Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD) (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X)) (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X)))) ∧ IsUnit (ckern (SequenceOperators.piF1 hG ΩD) (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, Koₜ, Cₜ, Koₚₜ, Cₚₜ, _, _, _, hT⟩ := ops_exist_dir ((L - 1) / 2) (by omega) G hGc hG hN
  obtain ⟨a, ha, hX⟩ := hA cₜ Koₜ Cₜ Koₚₜ Cₚₜ (by assumption)
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc ΩD hwide
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  skip
  exact hT S hSh hMC.hRM2' hMC.hRM18 hMC.hRM11 hMC.hR1' hMC.hn hGG ΩD (H.toDir hwide) hwide (hγ ▸ hsmallT) hXc hαc hKαc hKαc' hε' hα512 hω hαZ hMC.hM hMC.hR hMC.hRMb hMC.hRMs4 hsmallT hT0 hMC.hRMθs hMC.hRMθc hMC.hRMc hMC.hRMa hMC.hRMq hMC.hRMq2 hMC.hRMs8 hMC.hRMc8 hMC.hRMd2 hMC.hRMds hMC.hRMp2 hMC.hRMps hMC.hRMsum hMC.hRMsum2 hMC.hRMss hMC.hR1 hMC.hRM2' hMC.hRMn hMC.hcutS (esf_pos S) hε1 hMC.hΘ (dsf1_pos S N) (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) hMC.hRMs₁ hMC.hRM1₁ hMC.hRMF hcD hc0 (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') 

set_option maxHeartbeats 6400000 in
/-- `cov0_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem cov0_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (huG : ∀ x, u x ∈ G.complexified) (hu : ∀ x (Z : (Matrix (Fin N) (Fin N) ℂ)), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖) (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ lam : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ), SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) ((cfgX X).gauge u) aa ΩD (fun z => Ad (u z) (lam z)) = fun x => Ad (u x) (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX X) aa ΩD lam x)) ∧ (∀ lam : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ), PsD S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) ((cfgX X).gauge u) aa ΩD (fun z => Ad (u z) (lam z)) = fun x => Ad (u x) (PsD S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX X) aa ΩD lam x)) ∧ (∀ lam : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ), RsD S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) ((cfgX X).gauge u) aa ΩD (fun z => Ad (u z) (lam z)) = fun x => Ad (u x) (RsD S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX X) aa ΩD lam x)) ∧ (∀ μ : SequenceIndex.BPt S → (Matrix (Fin N) (Fin N) ℂ), blockInvD S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) ((cfgX X).gauge u) aa ΩD (fun y => Ad (SFCov.uB S u y) (μ y)) = fun y => Ad (SFCov.uB S u y) (blockInvD S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX X) aa ΩD μ y)) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := cov0_dir ((L - 1) / 2) (by omega) G hGc hN hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro u huG hu aa ΩD
  exact hT S hSh hMC.hRM2' hMC.hn hXr hα0 hαc.le u huG hu aa ΩD

set_option maxHeartbeats 6400000 in
/-- `cov1_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem cov1_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (huG : ∀ x, u x ∈ G.complexified) (hu : ∀ x (Z : (Matrix (Fin N) (Fin N) ℂ)), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖) (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))) (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0), (∀ A : Form1 N (SequenceAverages.N0 S), GsD S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) ((cfgX X).gauge u) aa ΩD ha (AdF1 u A) = AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX X) aa ΩD ha A)) ∧ DeltaAD S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) ((cfgX X).gauge u) aa ΩD ha * SFCov.AdL1 S u = SFCov.AdL1 S u * DeltaAD S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX X) aa ΩD ha := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := cov1_dir ((L - 1) / 2) (by omega) G hGc hN hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro u huG hu aa ΩD ha
  exact hT S hSh hMC.hRM2' hMC.hn hXr hα0 hαc.le u huG hu aa ΩD ha

set_option maxHeartbeats 6400000 in
/-- `cov2_dir` at a small field: `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a_sf` (`small_field_setting`), for a domain `Ω_D` with
`Ω_1 ⊂ Ω_D⁻`; the numbers depend on `L`, `N`, `G` only. -/
theorem cov2_sfD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ), RegField S X α₁ →
        0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (huG : ∀ x, u x ∈ G.complexified) (hu : ∀ x (Z : (Matrix (Fin N) (Fin N) ℂ)), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖) (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))), SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) ((cfgX X).gauge u) aa * SFCov.AdL0 S u = SFCov.AdL0 S u * SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX X) aa ∧ CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) ((cfgX X).gauge u) aa ΩD) (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) ((cfgX X).gauge u)) (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) ((cfgX X).gauge u)) * SFCov.AdLB S u = SFCov.AdLB S u * CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX X) aa ΩD) (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX X)) (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX X)) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨cₜ, hcₜ, hT⟩ := cov2_dir ((L - 1) / 2) (by omega) G hGc hN hG
  obtain ⟨a, ha, hX⟩ := hA cₜ 0 0 0 0 hcₜ
  refine ⟨m0, hm0, a, ha, fun S hS hm hR => ?_⟩
  obtain ⟨hMC, hXa⟩ := hX S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  intro X α₁ hXr hα0 hαa hXc
  obtain ⟨H, hαc, hKαc, hKαc', hε', hα512, hω, hαZ, hsmallT, hcD, hc0, -⟩ := hXa X α₁ hXr hα0 hαa
  have hγ : gammaB N / 4 = ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 := rfl
  have hT0 : CTd S N (dsf0 S) 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 := by
    rw [CTd_zero, zero_mul]; unfold gammaB; positivity
  have hε1 := esf_le_one S
  intro u huG hu aa ΩD
  exact hT S hSh hMC.hRM2' hMC.hn hXr hα0 hαc.le u huG hu aa ΩD

end SFBounds
end CoreLean

end
