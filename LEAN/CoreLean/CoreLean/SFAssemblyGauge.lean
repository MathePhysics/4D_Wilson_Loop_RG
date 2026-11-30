/-
`thm:small-field`, the last sentence ("by the covariance (iii) they hold, with the same numbers, at the transforms of `𝐔`
by the gauge transformations of `T^{(0)}`"): the bounds (iv)–(viii) of `SFAssemblyLoc` at `𝐔^u` for a gauge
transformation `u` with values in `G`, for the transformed sources `Ad_uλ`, with the same numbers. The operators at
`𝐔^u` are the conjugates of those at `𝐔` (`cov0_sfL`, `cov1_sfL`), the differences are covariant (`Dfw_gauge`,
`Dbw_gauge`, `Lap_gauge`, `Ds1_gauge`, `DsUc_gauge`), and the norms are invariant (`SFGaugeTransfer`); the Hölder norms
are those of `eq:holder` with the transports of the gauge field, here `1^u`.
-/
import CoreLean.SFGaugeTransfer

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open AverageHolo AxialReference AxialStraightLattice BlockPaths Blocks BoxGeometry CompressedInverse ConcretePairing InteriorSchauder LatticeKappa LatticePaths Lattices LocalLaplacian MeanTransports MultiscaleAverages NormedSpace PartitionUnity RegularAverages RelativeAverage SFAnalytic SFBox SFBox.SeqDomBox SFLocal SeqDom SequenceIndex SequenceOperators SmallFieldBlocks SmallFieldCoercivity SmallFieldDecay StraightExtension Transports

variable {N : ℕ}

set_option maxHeartbeats 6400000 in
/-- `DeltaA_Gs_pos_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem DeltaA_Gs_pos_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        (∀ μ x, (truncD S ΩD X) μ x ∈ G.lie) → ∀ J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ), (∀ μ x, J μ x ∈ G.lie) → SequenceOperators.piF1 hG ΩD J = J → J ≠ 0 → ((pairForm1 ((SequenceAverages.a0 S : ℝ) : ℂ) (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (AdF1 u J)) (AdF1 u J)).im = 0 ∧ 0 < (pairForm1 ((SequenceAverages.a0 S : ℝ) : ℂ) (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (AdF1 u J)) (AdF1 u J)).re) ∧ (∀ μ x, GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (AdF1 u J) μ x ∈ G.lie) ∧ ((pairForm1 ((SequenceAverages.a0 S : ℝ) : ℂ) (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (AdF1 u J)) (AdF1 u J)).im = 0 ∧ 0 < (pairForm1 ((SequenceAverages.a0 S : ℝ) : ℂ) (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (AdF1 u J)) (AdF1 u J)).re) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := DeltaA_Gs_pos_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `DeltaP_pos_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem DeltaP_pos_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ (hXr : ∀ μ x, (truncD S ΩD X) μ x ∈ G.lie) (lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ), (∀ x, lam x ∈ G.lie) → lam ≠ 0 → (SequenceOperators.pairForm0 (((SequenceAverages.a0 S : ℝ) : ℂ)) (SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam)) (AdF0 u lam)).im = 0 ∧ 0 < (SequenceOperators.pairForm0 (((SequenceAverages.a0 S : ℝ) : ℂ)) (SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam)) (AdF0 u lam)).re := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := DeltaP_pos_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gp_Dbw_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gp_Dbw_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' x : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y) {lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hsupp : ∀ x', x' ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ Λ) (ν : Fin 4), hs (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam)) x) ≤ SequenceAverages.a0 S * (2 * S.L * Real.exp (7 / 8 * (dsf0 S) * (S.L + 4)) * Cg S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * ((S.L : ℝ) ^ (S.toDomSeq).sc y * Λ)) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Gp_Dbw_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gp_Dstar_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gp_Dstar_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' x : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hsupp : ∀ μ x', x' ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Λ), hs (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) (AdF1 u lam)) x) ≤ SequenceAverages.a0 S * (Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * ((S.L : ℝ) ^ (S.toDomSeq).sc y * Λ)) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Gp_Dstar_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gp_grad_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gp_grad_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' x : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y) {f : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hsupp : ∀ μ x', x' ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → f μ x' = 0) (hbd : ∀ μ x', hs (f μ x') ≤ Λ), hs (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (fun z => ∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) μ ((AdF1 u f) μ) z) x) ≤ SequenceAverages.a0 S * (8 * Real.exp (7 / 8 * (dsf0 S) * (S.L + 2)) * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * ((S.L : ℝ) ^ (S.toDomSeq).sc y * Λ)) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Gp_grad_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gp_gradient_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gp_gradient_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' x : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y) {lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hsupp : ∀ x', x' ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ Λ) (ν : Fin 4), hs (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam)) x) ≤ SequenceAverages.a0 S * (Cg S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * ((S.L : ℝ) ^ (S.toDomSeq).sc y * Λ)) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Gp_gradient_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gp_holder_Dbw_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gp_holder_Dbw_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ detB S.toDomSeq) {lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {F : ℝ} (hF : 0 ≤ F) (hsupp : ∀ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ F) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi) (hζs : ∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi) (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) (ν : Fin 4), Transports.holderNorm S.L S.k (Config.gauge SmallPlaquettes.triv u) β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam)) x) ≤ SequenceAverages.a0 S * Real.sqrt N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Khb S N (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β * (16 * (S.L : ℝ) ^ 4 * Csc S N) * (S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * F))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Gp_holder_Dbw_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gp_holder_Dstar_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gp_holder_Dstar_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ detB S.toDomSeq) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Γ : ℝ} (hΓ : 0 ≤ Γ) (hsupp : ∀ μ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Γ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi) (hζs : ∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi) (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β), Transports.holderNorm S.L S.k (Config.gauge SmallPlaquettes.triv u) β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) (AdF1 u lam)) x) ≤ SequenceAverages.a0 S * Real.sqrt N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Kv S N (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) β * (16 * (S.L : ℝ) ^ 3 * Csc S N) * (S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * Γ))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Gp_holder_Dstar_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gp_holder_fw_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gp_holder_fw_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ detB S.toDomSeq) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Γ : ℝ} (hΓ : 0 ≤ Γ) (hsupp : ∀ μ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Γ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi) (hζs : ∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi) (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β), Transports.holderNorm S.L S.k (Config.gauge SmallPlaquettes.triv u) β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) μ ((AdF1 u lam) μ)) x) ≤ Ncb S * (SequenceAverages.a0 S * Real.sqrt N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Kv S N (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) β * (16 * (S.L : ℝ) ^ 3 * Csc S N) * (S.L : ℝ) ^ (S.toDomSeq).sc y * (Real.exp (7 / 8 * (dsf0 S) * (8 * (S.L : ℝ) ^ 2 + S.L + 4)) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y'))) * (2 * Γ))))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Gp_holder_fw_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gp_holder_grad_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gp_holder_grad_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ detB S.toDomSeq) {lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {F : ℝ} (hF : 0 ≤ F) (hsupp : ∀ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ F) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi) (hζs : ∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi) (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) (ν : Fin 4), Transports.holderNorm S.L S.k (Config.gauge SmallPlaquettes.triv u) β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam)) x) ≤ SequenceAverages.a0 S * Real.sqrt N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Kh S N (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β * (16 * (S.L : ℝ) ^ 4 * Csc S N) * (S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * F))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Gp_holder_grad_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gp_holder_second_bw_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gp_holder_second_bw_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ detB S.toDomSeq) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Γ Λm β : ℝ} (hΓ : 0 ≤ Γ) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β < 1) (hsupp : ∀ μ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Γ) (hmod : ∀ μ (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi) (hζs : ∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi) (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) (ν : Fin 4), Transports.holderNorm S.L S.k (Config.gauge SmallPlaquettes.triv u) β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) (AdF1 u lam))) x) ≤ (2 + 8 * α₁ * (S.L : ℝ) ^ 2) * (N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (K2h S N (dsf0 S) α₁ β * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * (Λm + Γ))))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Gp_holder_second_bw_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gp_holder_second_bwfw_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gp_holder_second_bwfw_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ detB S.toDomSeq) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Γ Λm β : ℝ} (hΓ : 0 ≤ Γ) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β < 1) (hsupp : ∀ μ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Γ) (hmod : ∀ μ (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi) (hζs : ∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi) (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) (ν : Fin 4), Transports.holderNorm S.L S.k (Config.gauge SmallPlaquettes.triv u) β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (fun z => ∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) μ ((AdF1 u lam) μ) z)) x) ≤ NW S * ((2 + 8 * α₁ * (S.L : ℝ) ^ 2) * (N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (K2h S N (dsf0 S) α₁ β * (Real.exp (7 / 8 * (dsf0 S) * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y'))) * (Lw S α₁ Γ Λm + 2 * Γ)))))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Gp_holder_second_bwfw_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gp_holder_second_fw_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gp_holder_second_fw_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ detB S.toDomSeq) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Γ Λm β : ℝ} (hΓ : 0 ≤ Γ) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β < 1) (hsupp : ∀ μ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Γ) (hmod : ∀ μ (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi) (hζs : ∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi) (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) (ν : Fin 4), Transports.holderNorm S.L S.k (Config.gauge SmallPlaquettes.triv u) β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (fun z => ∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) μ ((AdF1 u lam) μ) z)) x) ≤ NW S * (N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (K2h S N (dsf0 S) α₁ β * (Real.exp (7 / 8 * (dsf0 S) * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y'))) * (Lw S α₁ Γ Λm + 2 * Γ))))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Gp_holder_second_fw_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gp_holder_second_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gp_holder_second_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ detB S.toDomSeq) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Γ Λm β : ℝ} (hΓ : 0 ≤ Γ) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β < 1) (hsupp : ∀ μ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Γ) (hmod : ∀ μ (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi) (hζs : ∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi) (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) (ν : Fin 4), Transports.holderNorm S.L S.k (Config.gauge SmallPlaquettes.triv u) β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) (AdF1 u lam))) x) ≤ N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (K2h S N (dsf0 S) α₁ β * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * (Λm + Γ)))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Gp_holder_second_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gp_l2_bw_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gp_l2_bw_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh) (hhs : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) {lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam x = 0) {lam' : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls' : ∀ μ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam' μ x = 0), √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam)) x)) ≤ SequenceAverages.a0 S * (12 * S.L * (Real.exp (2 * (dsf0 S)) * Real.exp (-((dsf0 S) * S.dF y y')) * Hh) * (Csc S N * Real.exp (2 * (dsf0 S)) * ((S.L : ℝ) ^ (S.toDomSeq).sc y' * √(∑ x, hs2 ((AdF0 u lam) x))))) ∧ √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) (AdF1 u lam'))) x)) ≤ 12 * S.L * (Real.exp (2 * (dsf0 S)) * Real.exp (-((dsf0 S) * S.dF y y')) * Hh) * (Csc S N * Real.exp (2 * (dsf0 S)) * √(∑ x, ∑ μ : Fin 4, hs2 ((AdF1 u lam') μ x))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Gp_l2_bw_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gp_l2_dual_bwfw_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gp_l2_dual_bwfw_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh) (hhs : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) {lam : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ κ ν x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam κ ν x = 0), √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (∑ κ : Fin 4, ∑ ν : Fin 4, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) κ (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν ((fun i => AdF1 u (lam i)) κ ν))) x)) ≤ Hh * (K2Lb S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 ((fun i => AdF1 u (lam i)) κ ν x))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Gp_l2_dual_bwfw_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gp_l2_dual_fwbw_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gp_l2_dual_fwbw_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh) (hhs : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) {lam : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ κ ν x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam κ ν x = 0), √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (∑ κ : Fin 4, ∑ ν : Fin 4, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) κ (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν ((fun i => AdF1 u (lam i)) κ ν))) x)) ≤ Hh * (K2Lb S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 ((fun i => AdF1 u (lam i)) κ ν x))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Gp_l2_dual_fwbw_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gp_l2_dual_fwfw_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gp_l2_dual_fwfw_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh) (hhs : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) {lam : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ κ ν x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam κ ν x = 0), √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (∑ κ : Fin 4, ∑ ν : Fin 4, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) κ (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν ((fun i => AdF1 u (lam i)) κ ν))) x)) ≤ Hh * (K2Lb S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 ((fun i => AdF1 u (lam i)) κ ν x))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Gp_l2_dual_fwfw_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gp_l2_dual_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gp_l2_dual_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh) (hhs : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) {lam : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ κ ν x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam κ ν x = 0), √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (∑ κ : Fin 4, ∑ ν : Fin 4, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) κ (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν ((fun i => AdF1 u (lam i)) κ ν))) x)) ≤ Hh * (K2L S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 ((fun i => AdF1 u (lam i)) κ ν x))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Gp_l2_dual_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gp_l2_fw_bw_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gp_l2_fw_bw_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh) (hhs : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ μ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam μ x = 0), √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) μ ((AdF1 u lam) μ))) x)) ≤ 8 * (12 * S.L * (Real.exp (2 * (dsf0 S)) * (Real.exp ((dsf0 S) * (S.L + 2)) * Real.exp (-((dsf0 S) * S.dF y y'))) * Hh) * (4 * Csc S N * √(∑ x, ∑ μ : Fin 4, hs2 ((AdF1 u lam) μ x)))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Gp_l2_fw_bw_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gp_l2_fw_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gp_l2_fw_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh) (hhs : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ μ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam μ x = 0), √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) μ ((AdF1 u lam) μ)) x)) ≤ SequenceAverages.a0 S * (8 * ((S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (2 * (dsf0 S)) * (Real.exp ((dsf0 S) * (S.L + 2)) * Real.exp (-((dsf0 S) * S.dF y y'))) * Hh * (4 * Csc S N * √(∑ x, ∑ μ : Fin 4, hs2 ((AdF1 u lam) μ x))))) ∧ √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) μ ((AdF1 u lam) μ))) x)) ≤ 8 * (3 * S.L * (Real.exp (2 * (dsf0 S)) * (Real.exp ((dsf0 S) * (S.L + 2)) * Real.exp (-((dsf0 S) * S.dF y y'))) * Hh) * (4 * Csc S N * √(∑ x, ∑ μ : Fin 4, hs2 ((AdF1 u lam) μ x)))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Gp_l2_fw_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gp_l2_second_bw_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gp_l2_second_bw_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh) (hhs : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) {lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam x = 0), (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) κ (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam))) x)) ≤ Hh * (K2Lb S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * √(∑ x, hs2 ((AdF0 u lam) x)))) ∧ (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) κ (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam))) x)) ≤ Hh * (K2Lb S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * √(∑ x, hs2 ((AdF0 u lam) x)))) ∧ (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) κ (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam))) x)) ≤ Hh * (K2Lb S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * √(∑ x, hs2 ((AdF0 u lam) x)))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Gp_l2_second_bw_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gp_l2_second_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gp_l2_second_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh) (hhs : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) {lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam x = 0), √(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) κ (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam))) x)) ≤ Hh * (K2L S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * √(∑ x, hs2 ((AdF0 u lam) x))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Gp_l2_second_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gp_l2_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gp_l2_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh) (hhs : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) {lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam x = 0) {lam' : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls' : ∀ μ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam' μ x = 0), √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) x)) ≤ SequenceAverages.a0 S ^ 2 * ((S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (2 * (dsf0 S)) * Real.exp (-((dsf0 S) * S.dF y y')) * Hh * (Csc S N * Real.exp (2 * (dsf0 S)) * ((S.L : ℝ) ^ (S.toDomSeq).sc y' * √(∑ x, hs2 ((AdF0 u lam) x))))) ∧ √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam)) x)) ≤ SequenceAverages.a0 S * (3 * S.L * (Real.exp (2 * (dsf0 S)) * Real.exp (-((dsf0 S) * S.dF y y')) * Hh) * (Csc S N * Real.exp (2 * (dsf0 S)) * ((S.L : ℝ) ^ (S.toDomSeq).sc y' * √(∑ x, hs2 ((AdF0 u lam) x))))) ∧ √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) (AdF1 u lam')) x)) ≤ SequenceAverages.a0 S * ((S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (2 * (dsf0 S)) * Real.exp (-((dsf0 S) * S.dF y y')) * Hh * (Csc S N * Real.exp (2 * (dsf0 S)) * √(∑ x, ∑ μ : Fin 4, hs2 ((AdF1 u lam') μ x)))) ∧ √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) (AdF1 u lam'))) x)) ≤ 3 * S.L * (Real.exp (2 * (dsf0 S)) * Real.exp (-((dsf0 S) * S.dF y y')) * Hh) * (Csc S N * Real.exp (2 * (dsf0 S)) * √(∑ x, ∑ μ : Fin 4, hs2 ((AdF1 u lam') μ x))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Gp_l2_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gp_lap_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gp_lap_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' x : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y) (hxD : x ∈ ΩD) {lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hsupp : ∀ x', x' ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ Λ), hs (Lap (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam)) x) ≤ CDel S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * Λ := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Gp_lap_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gp_pos_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gp_pos_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ (hXr : ∀ μ x, (truncD S ΩD X) μ x ∈ G.lie) (lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ), (∀ x, lam x ∈ G.lie) → piD ΩD lam = lam → lam ≠ 0 → (SequenceOperators.pairForm0 (((SequenceAverages.a0 S : ℝ) : ℂ)) (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam)) (AdF0 u lam)).im = 0 ∧ 0 < (SequenceOperators.pairForm0 (((SequenceAverages.a0 S : ℝ) : ℂ)) (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam)) (AdF0 u lam)).re := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Gp_pos_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gp_second_bw_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gp_second_bw_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' x : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Gb Λm β : ℝ} (hGb : 0 ≤ Gb) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (hsupp : ∀ μ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Gb) (hmod : ∀ μ (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) (ν : Fin 4), hs (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) (AdF1 u lam))) x) ≤ 2 * Real.exp (7 / 8 * (dsf0 S) * (S.L + 4)) * (SFBHyp.C2nd S N 1 (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β * (Λm + Gb)) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Gp_second_bw_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gp_second_bwfw_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gp_second_bwfw_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' x : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Gb Λm β : ℝ} (hGb : 0 ≤ Gb) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (hsupp : ∀ μ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Gb) (hmod : ∀ μ (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) (ν : Fin 4), hs (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (fun z => ∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) μ ((AdF1 u lam) μ) z)) x) ≤ 2 * Real.exp (7 / 8 * (dsf0 S) * (S.L + 4)) * (NW S * SFBHyp.C2nd S N 1 (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β * Real.exp (7 / 8 * (dsf0 S) * (16 * (S.L : ℝ) ^ 2 + S.L)) * (Lw S α₁ Gb Λm + 2 * Gb)) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Gp_second_bwfw_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gp_second_fw_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gp_second_fw_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' x : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Gb Λm β : ℝ} (hGb : 0 ≤ Gb) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (hsupp : ∀ μ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Gb) (hmod : ∀ μ (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) (ν : Fin 4), hs (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (fun z => ∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) μ ((AdF1 u lam) μ) z)) x) ≤ NW S * (SFBHyp.C2nd S N 1 (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β * (Real.exp (7 / 8 * (dsf0 S) * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y'))) * (Lw S α₁ Gb Λm + 2 * Gb)) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Gp_second_fw_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gp_second_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gp_second_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' x : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Gb Λm β : ℝ} (hGb : 0 ≤ Gb) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (hsupp : ∀ μ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Gb) (hmod : ∀ μ (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) (ν : Fin 4), hs (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) (AdF1 u lam))) x) ≤ SFBHyp.C2nd S N 1 (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * (Λm + Gb) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Gp_second_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gp_values_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gp_values_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' x : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y) {lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hsupp : ∀ x', x' ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ Λ), hs (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) x) ≤ (SequenceAverages.a0 S) ^ 2 * (Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * ((S.L : ℝ) ^ (2 * (S.toDomSeq).sc y) * Λ)) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Gp_values_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gs_bounds_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gs_bounds_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        (∀ {y y' z : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y → ∀ {J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {F Γ : ℝ}, 0 ≤ F → 0 ≤ Γ → (∀ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → J k x = 0) → (∀ μ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ x, nsq (fun k => J k x) ≤ F ^ 2) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) → √(nsq fun k => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') ((AdF1 u J) + DsUc ((cfgX (truncD S ΩD X)).gauge u) (fun i => AdF1 u (K i))) k z) ≤ SequenceAverages.a0 S ^ 2 * (Cv S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * ((S.L : ℝ) ^ (2 * (S.toDomSeq).sc y) * F + (S.L : ℝ) ^ (S.toDomSeq).sc y * Γ))) ∧ (∀ {y y' z : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y → ∀ {J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {F : ℝ}, 0 ≤ F → (∀ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → J k x = 0) → (∀ x, nsq (fun k => J k x) ≤ F ^ 2) → ∀ ν : Fin 4, √(nsq fun k => Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') ((AdF1 u J) + DsUc ((cfgX (truncD S ΩD X)).gauge u) 0) k) z) ≤ SequenceAverages.a0 S * (Cg S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * ((S.L : ℝ) ^ (S.toDomSeq).sc y * F + 0))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_bounds_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), KoW, CW', Koₜ, Cₜ, ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gs_fw_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gs_fw_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → ∀ {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)}, (∀ ν k x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → K ν k x = 0) → ∀ {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) → (∀ x, |h x| ≤ Hh) → (√(∑ x, h x ^ 2 * nsq fun k => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ z => ∑ ν, Dfw 1 ((cfgX (truncD S ΩD X)).gauge u) ν ((fun i => AdF1 u (K i)) ν μ) z) k x) ≤ SequenceAverages.a0 S ^ 2 * (8 * ((S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (2 * (dsf1 S N)) * (Real.exp ((dsf1 S N) * (S.L + 2)) * Real.exp (-((dsf1 S N) * S.dF y y'))) * Hh * (4 * CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N)) * √(∑ x, ∑ ν : Fin 4, nsq fun k => (fun i => AdF1 u (K i)) ν k x))))) ∧ (√(∑ x, h x ^ 2 * ∑ μ : Fin 4, nsq fun k => Dfw 1 ((cfgX (truncD S ΩD X)).gauge u) μ (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ z => ∑ ν, Dfw 1 ((cfgX (truncD S ΩD X)).gauge u) ν ((fun i => AdF1 u (K i)) ν μ) z) k) x) ≤ SequenceAverages.a0 S ^ 2 * (8 * (3 * S.L * (Real.exp (2 * (dsf1 S N)) * (Real.exp ((dsf1 S N) * (S.L + 2)) * Real.exp (-((dsf1 S N) * S.dF y y'))) * Hh) * (4 * CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N)) * √(∑ x, ∑ ν : Fin 4, nsq fun k => (fun i => AdF1 u (K i)) ν k x))))) ∧ (√(∑ x, h x ^ 2 * ∑ μ : Fin 4, nsq fun k => Dbw 1 ((cfgX (truncD S ΩD X)).gauge u) μ (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ z => ∑ ν, Dfw 1 ((cfgX (truncD S ΩD X)).gauge u) ν ((fun i => AdF1 u (K i)) ν μ) z) k) x) ≤ SequenceAverages.a0 S ^ 2 * (8 * (12 * S.L * (Real.exp (2 * (dsf1 S N)) * (Real.exp ((dsf1 S N) * (S.L + 2)) * Real.exp (-((dsf1 S N) * S.dF y y'))) * Hh) * (4 * CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N)) * √(∑ x, ∑ ν : Fin 4, nsq fun k => (fun i => AdF1 u (K i)) ν k x))))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_fw_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), KoW, CW', Koₜ, Cₜ, ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gs_holder_Dbw_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gs_holder_Dbw_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y' ∈ detB S.toDomSeq → ∀ {J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {F : ℝ}, 0 ≤ F → (∀ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → J k x = 0) → (∀ x, nsq (fun k => J k x) ≤ F ^ 2) → ∀ {β : ℝ}, 0 < β → β < 1 → ∀ (k0 ν : Fin 4), ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi → (∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) → (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) → Transports.holderNorm S.L S.k (Config.gauge SmallPlaquettes.triv u) β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') ((AdF1 u J) + DsUc ((cfgX (truncD S ΩD X)).gauge u) 0) k0) x) ≤ SequenceAverages.a0 S * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Khb S N (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (16 * (S.L : ℝ) ^ 4 * (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) * (S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * F)))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_holder_Dbw_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), KoW, CW', Koₜ, Cₜ, ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gs_holder_fw_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gs_holder_fw_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y' ∈ detB S.toDomSeq → ∀ {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {Γ : ℝ}, 0 ≤ Γ → (∀ ν k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → K ν k x = 0) → (∀ ν x, nsq (fun k => K ν k x) ≤ Γ ^ 2) → ∀ {β : ℝ}, 0 < β → β < 1 → ∀ (k0 : Fin 4), ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi → (∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) → (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) → Transports.holderNorm S.L S.k (Config.gauge SmallPlaquettes.triv u) β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ z => ∑ ν, Dfw 1 ((cfgX (truncD S ΩD X)).gauge u) ν ((fun i => AdF1 u (K i)) ν μ) z) k0 x) ≤ Ncb S * (SequenceAverages.a0 S ^ 2 * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Kv S N (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) β * (16 * (S.L : ℝ) ^ 3 * (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N)))) * (S.L : ℝ) ^ (S.toDomSeq).sc y * (Real.exp (7 / 8 * (dsf1 S N) * (8 * (S.L : ℝ) ^ 2 + S.L + 4)) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y'))) * (2 * Γ))))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_holder_fw_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), KoW, CW', Koₜ, Cₜ, ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gs_holder_second_bw_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gs_holder_second_bw_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y' ∈ detB S.toDomSeq → ∀ {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {Γ Λm : ℝ}, 0 ≤ Γ → 0 ≤ Λm → (∀ μ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) → ∀ {β : ℝ}, 0 < β → β < 1 → (∀ μ k (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) → ∀ (k0 ν : Fin 4), ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi → (∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) → (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) → Transports.holderNorm S.L S.k (Config.gauge SmallPlaquettes.triv u) β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (0 + DsUc ((cfgX (truncD S ΩD X)).gauge u) (fun i => AdF1 u (K i))) k0) x) ≤ SequenceAverages.a0 S * ((2 + 8 * α₁ * (S.L : ℝ) ^ 2) * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Real.sqrt N * (K2g S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * (Λm + Γ)))))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_holder_second_bw_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), KoW, CW', Koₜ, Cₜ, ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gs_holder_second_bwfw_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gs_holder_second_bwfw_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y' ∈ detB S.toDomSeq → ∀ {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {Γ Λm : ℝ}, 0 ≤ Γ → 0 ≤ Λm → (∀ μ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) → ∀ {β : ℝ}, 0 < β → β < 1 → (∀ μ k (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) → ∀ (k0 ν : Fin 4), ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi → (∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) → (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) → Transports.holderNorm S.L S.k (Config.gauge SmallPlaquettes.triv u) β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ z => ∑ ν, Dfw 1 ((cfgX (truncD S ΩD X)).gauge u) ν ((fun i => AdF1 u (K i)) ν μ) z) k0) x) ≤ NW S * (SequenceAverages.a0 S * ((2 + 8 * α₁ * (S.L : ℝ) ^ 2) * ((((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Real.sqrt N * (K2g S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (Real.exp (7 / 8 * (dsf1 S N) * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y'))) * (Lw S α₁ Γ Λm + 2 * Γ)))))))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_holder_second_bwfw_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), KoW, CW', Koₜ, Cₜ, ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gs_holder_second_fw_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gs_holder_second_fw_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y' ∈ detB S.toDomSeq → ∀ {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {Γ Λm : ℝ}, 0 ≤ Γ → 0 ≤ Λm → (∀ μ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) → ∀ {β : ℝ}, 0 < β → β < 1 → (∀ μ k (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) → ∀ (k0 ν : Fin 4), ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi → (∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) → (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) → Transports.holderNorm S.L S.k (Config.gauge SmallPlaquettes.triv u) β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ z => ∑ ν, Dfw 1 ((cfgX (truncD S ΩD X)).gauge u) ν ((fun i => AdF1 u (K i)) ν μ) z) k0) x) ≤ NW S * (SequenceAverages.a0 S * ((((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Real.sqrt N * (K2g S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (Real.exp (7 / 8 * (dsf1 S N) * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y'))) * (Lw S α₁ Γ Λm + 2 * Γ))))))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_holder_second_fw_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), KoW, CW', Koₜ, Cₜ, ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gs_holder_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gs_holder_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        (∀ {y y' : Site (SequenceAverages.N0 S)}, y' ∈ detB S.toDomSeq → ∀ {J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {F : ℝ}, 0 ≤ F → (∀ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → J k x = 0) → (∀ x, nsq (fun k => J k x) ≤ F ^ 2) → ∀ {β : ℝ}, 0 < β → β < 1 → ∀ (k0 ν : Fin 4), ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi → (∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) → (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) → Transports.holderNorm S.L S.k (Config.gauge SmallPlaquettes.triv u) β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') ((AdF1 u J) + DsUc ((cfgX (truncD S ΩD X)).gauge u) 0) k0) x) ≤ SequenceAverages.a0 S * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Kh S N (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (16 * (S.L : ℝ) ^ 4 * (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) * (S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * F))))) ∧ (∀ {y y' : Site (SequenceAverages.N0 S)}, y' ∈ detB S.toDomSeq → ∀ {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {Γ : ℝ}, 0 ≤ Γ → (∀ μ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) → ∀ {β : ℝ}, 0 < β → β < 1 → ∀ (k0 : Fin 4), ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi → (∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) → (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) → Transports.holderNorm S.L S.k (Config.gauge SmallPlaquettes.triv u) β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (0 + DsUc ((cfgX (truncD S ΩD X)).gauge u) (fun i => AdF1 u (K i))) k0 x) ≤ SequenceAverages.a0 S ^ 2 * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Kv S N (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) β * (16 * (S.L : ℝ) ^ 3 * (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N)))) * (S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * Γ)))) ∧ (∀ {y y' : Site (SequenceAverages.N0 S)}, y' ∈ detB S.toDomSeq → ∀ {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {Γ Λm : ℝ}, 0 ≤ Γ → 0 ≤ Λm → (∀ μ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) → ∀ {β : ℝ}, 0 < β → β < 1 → (∀ μ k (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) → ∀ (k0 ν : Fin 4), ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi → (∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) → (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) → Transports.holderNorm S.L S.k (Config.gauge SmallPlaquettes.triv u) β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (0 + DsUc ((cfgX (truncD S ΩD X)).gauge u) (fun i => AdF1 u (K i))) k0) x) ≤ SequenceAverages.a0 S * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Real.sqrt N * (K2g S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * (Λm + Γ)))))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_holder_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), KoW, CW', Koₜ, Cₜ, ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gs_interchange_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gs_interchange_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        (∀ {y y' z : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y → ∀ {J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {F : ℝ}, 0 ≤ F → (∀ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → J k x = 0) → (∀ x, nsq (fun k => J k x) ≤ F ^ 2) → ∀ ν : Fin 4, √(nsq fun k => Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') ((AdF1 u J) + DsUc ((cfgX (truncD S ΩD X)).gauge u) 0) k) z) ≤ SequenceAverages.a0 S * (2 * S.L * Real.exp (7 / 8 * (dsf1 S N) * (S.L + 4)) * Cg S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * ((S.L : ℝ) ^ (S.toDomSeq).sc y * F))) ∧ (∀ {y y' z : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y → ∀ {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {Γ : ℝ}, 0 ≤ Γ → (∀ ν k x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → K ν k x = 0) → (∀ ν x, nsq (fun k => K ν k x) ≤ Γ ^ 2) → √(nsq fun k => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => ∑ ν, Dfw 1 ((cfgX (truncD S ΩD X)).gauge u) ν ((fun i => AdF1 u (K i)) ν μ) x) k z) ≤ SequenceAverages.a0 S ^ 2 * (8 * Real.exp (7 / 8 * (dsf1 S N) * (S.L + 2)) * Cv S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * ((S.L : ℝ) ^ (S.toDomSeq).sc y * Γ))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_interchange_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), KoW, CW', Koₜ, Cₜ, ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gs_l2_bw_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gs_l2_bw_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → ∀ {J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)}, (∀ k x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → J k x = 0) → (∀ μ k x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → K μ k x = 0) → ∀ {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) → (∀ x, |h x| ≤ Hh) → √(∑ x, h x ^ 2 * ∑ ν : Fin 4, nsq fun k => Dbw 1 ((cfgX (truncD S ΩD X)).gauge u) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') ((AdF1 u J) + DsUc ((cfgX (truncD S ΩD X)).gauge u) (fun i => AdF1 u (K i))) k) x) ≤ SequenceAverages.a0 S ^ 2 * (12 * S.L * (Real.exp (2 * (dsf1 S N)) * Real.exp (-((dsf1 S N) * S.dF y y')) * Hh) * (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N)) * Real.exp (2 * (dsf1 S N)) * ((S.L : ℝ) ^ (S.toDomSeq).sc y' * √(∑ x, nsq fun k => (AdF1 u J) k x) + √(∑ x, ∑ μ : Fin 4, nsq fun k => (fun i => AdF1 u (K i)) μ k x)))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_l2_bw_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), KoW, CW', Koₜ, Cₜ, ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gs_l2_dual_bwfw_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gs_l2_dual_bwfw_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → ∀ {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) → (∀ x, |h x| ≤ Hh) → ∀ {K : Fin 4 → Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)}, (∀ κ ν μ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → K κ ν μ x = 0) → √(∑ x, h x ^ 2 * nsq fun μ => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => ∑ κ : Fin 4, ∑ ν : Fin 4, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) κ (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν ((fun i j => AdF1 u (K i j)) κ ν μ))) μ x) ≤ Hh * (K2Lb S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun μ => (fun i j => AdF1 u (K i j)) κ ν μ x)) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_l2_dual_bwfw_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), KoW, CW', Koₜ, Cₜ, ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gs_l2_dual_fwbw_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gs_l2_dual_fwbw_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → ∀ {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) → (∀ x, |h x| ≤ Hh) → ∀ {K : Fin 4 → Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)}, (∀ κ ν μ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → K κ ν μ x = 0) → √(∑ x, h x ^ 2 * nsq fun μ => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => ∑ κ : Fin 4, ∑ ν : Fin 4, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) κ (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν ((fun i j => AdF1 u (K i j)) κ ν μ))) μ x) ≤ Hh * (K2Lb S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun μ => (fun i j => AdF1 u (K i j)) κ ν μ x)) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_l2_dual_fwbw_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), KoW, CW', Koₜ, Cₜ, ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gs_l2_dual_fwfw_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gs_l2_dual_fwfw_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → ∀ {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) → (∀ x, |h x| ≤ Hh) → ∀ {K : Fin 4 → Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)}, (∀ κ ν μ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → K κ ν μ x = 0) → √(∑ x, h x ^ 2 * nsq fun μ => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => ∑ κ : Fin 4, ∑ ν : Fin 4, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) κ (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν ((fun i j => AdF1 u (K i j)) κ ν μ))) μ x) ≤ Hh * (K2Lb S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun μ => (fun i j => AdF1 u (K i j)) κ ν μ x)) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_l2_dual_fwfw_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), KoW, CW', Koₜ, Cₜ, ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gs_l2_dual_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gs_l2_dual_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → ∀ {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) → (∀ x, |h x| ≤ Hh) → ∀ {K : Fin 4 → Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)}, (∀ κ ν μ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → K κ ν μ x = 0) → √(∑ x, h x ^ 2 * nsq fun μ => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => ∑ κ : Fin 4, ∑ ν : Fin 4, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) κ (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν ((fun i j => AdF1 u (K i j)) κ ν μ))) μ x) ≤ Hh * (K2L S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun μ => (fun i j => AdF1 u (K i j)) κ ν μ x)) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_l2_dual_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), KoW, CW', Koₜ, Cₜ, ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gs_l2_second_bw_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gs_l2_second_bw_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → ∀ {J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)}, (∀ k x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → J k x = 0) → ∀ {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) → (∀ x, |h x| ≤ Hh) → (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) κ (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') ((AdF1 u J) + DsUc ((cfgX (truncD S ΩD X)).gauge u) 0) k)) x) ≤ Hh * (K2Lb S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * √(∑ x, nsq fun k => (AdF1 u J) k x))) ∧ (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) κ (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') ((AdF1 u J) + DsUc ((cfgX (truncD S ΩD X)).gauge u) 0) k)) x) ≤ Hh * (K2Lb S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * √(∑ x, nsq fun k => (AdF1 u J) k x))) ∧ (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) κ (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') ((AdF1 u J) + DsUc ((cfgX (truncD S ΩD X)).gauge u) 0) k)) x) ≤ Hh * (K2Lb S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * √(∑ x, nsq fun k => (AdF1 u J) k x))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_l2_second_bw_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), KoW, CW', Koₜ, Cₜ, ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gs_l2_second_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gs_l2_second_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → ∀ {J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)}, (∀ k x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → J k x = 0) → ∀ {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) → (∀ x, |h x| ≤ Hh) → √(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) κ (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') ((AdF1 u J) + DsUc ((cfgX (truncD S ΩD X)).gauge u) 0) k)) x) ≤ Hh * (K2L S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * √(∑ x, nsq fun k => (AdF1 u J) k x)) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_l2_second_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), KoW, CW', Koₜ, Cₜ, ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gs_l2_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gs_l2_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → ∀ {J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)}, (∀ k x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → J k x = 0) → (∀ μ k x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → K μ k x = 0) → ∀ {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) → (∀ x, |h x| ≤ Hh) → √(∑ x, h x ^ 2 * nsq fun k => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') ((AdF1 u J) + DsUc ((cfgX (truncD S ΩD X)).gauge u) (fun i => AdF1 u (K i))) k x) ≤ SequenceAverages.a0 S ^ 2 * ((S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (2 * (dsf1 S N)) * Real.exp (-((dsf1 S N) * S.dF y y')) * Hh * (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N)) * Real.exp (2 * (dsf1 S N)) * ((S.L : ℝ) ^ (S.toDomSeq).sc y' * √(∑ x, nsq fun k => (AdF1 u J) k x) + √(∑ x, ∑ μ : Fin 4, nsq fun k => (fun i => AdF1 u (K i)) μ k x)))) ∧ √(∑ x, h x ^ 2 * ∑ ν : Fin 4, nsq fun k => Dfw 1 ((cfgX (truncD S ΩD X)).gauge u) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') ((AdF1 u J) + DsUc ((cfgX (truncD S ΩD X)).gauge u) (fun i => AdF1 u (K i))) k) x) ≤ SequenceAverages.a0 S ^ 2 * (3 * S.L * (Real.exp (2 * (dsf1 S N)) * Real.exp (-((dsf1 S N) * S.dF y y')) * Hh) * (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N)) * Real.exp (2 * (dsf1 S N)) * ((S.L : ℝ) ^ (S.toDomSeq).sc y' * √(∑ x, nsq fun k => (AdF1 u J) k x) + √(∑ x, ∑ μ : Fin 4, nsq fun k => (fun i => AdF1 u (K i)) μ k x)))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_l2_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), KoW, CW', Koₜ, Cₜ, ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gs_lap_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gs_lap_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' z : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y → z ∈ ΩDm S ΩD → ∀ {J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {F : ℝ}, 0 ≤ F → (∀ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → J k x = 0) → (∀ x, nsq (fun k => J k x) ≤ F ^ 2) → √(nsq fun k => Lap (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') ((AdF1 u J) + DsUc ((cfgX (truncD S ΩD X)).gauge u) 0) k) z) ≤ CDel S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N)) + 81 * CZ N * α₁ * (S.L : ℝ) ^ 4 + 6912 * N * (S.L : ℝ) ^ 2) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * (F + ((S.L : ℝ) ^ (S.toDomSeq).sc y)⁻¹ * 0) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_lap_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), KoW, CW', Koₜ, Cₜ, ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gs_second_bw_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gs_second_bw_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' z : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y → ∀ {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {Γ Λm β : ℝ}, 0 ≤ Γ → 0 ≤ Λm → 0 < β → β ≤ 1 / 2 → (∀ μ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) → (∀ μ k (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) → ∀ ν : Fin 4, √(nsq fun k => Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (0 + DsUc ((cfgX (truncD S ΩD X)).gauge u) (fun i => AdF1 u (K i))) k) z) ≤ 2 * Real.exp (7 / 8 * (dsf1 S N) * (S.L + 4)) * (SequenceAverages.a0 S * (SFBHyp.C2nd S N 4 (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (Λm + Γ))) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_second_bw_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), KoW, CW', Koₜ, Cₜ, ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gs_second_bwfw_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gs_second_bwfw_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' z : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y → ∀ {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {Γ Λm β : ℝ}, 0 ≤ Γ → 0 ≤ Λm → 0 < β → β ≤ 1 / 2 → (∀ μ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) → (∀ μ k (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) → ∀ ν : Fin 4, √(nsq fun k => Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ z => ∑ ν, Dfw 1 ((cfgX (truncD S ΩD X)).gauge u) ν ((fun i => AdF1 u (K i)) ν μ) z) k) z) ≤ 2 * Real.exp (7 / 8 * (dsf1 S N) * (S.L + 4)) * (NW S * (SequenceAverages.a0 S * (SFBHyp.C2nd S N 4 (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * Real.exp (7 / 8 * (dsf1 S N) * (16 * (S.L : ℝ) ^ 2 + S.L)) * (Lw S α₁ Γ Λm + 2 * Γ)))) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_second_bwfw_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), KoW, CW', Koₜ, Cₜ, ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Gs_second_fw_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Gs_second_fw_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ {y y' z : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y → ∀ {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {Γ Λm β : ℝ}, 0 ≤ Γ → 0 ≤ Λm → 0 < β → β ≤ 1 / 2 → (∀ μ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) → (∀ μ k (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) → ∀ ν : Fin 4, √(nsq fun k => Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ z => ∑ ν, Dfw 1 ((cfgX (truncD S ΩD X)).gauge u) ν ((fun i => AdF1 u (K i)) ν μ) z) k) z) ≤ NW S * (SequenceAverages.a0 S * (SFBHyp.C2nd S N 4 (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (Real.exp (7 / 8 * (dsf1 S N) * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y'))) * (Lw S α₁ Γ Λm + 2 * Γ))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_second_fw_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), KoW, CW', Koₜ, Cₜ, ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Mop_pos_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Mop_pos_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ (hXr : ∀ μ x, (truncD S ΩD X) μ x ∈ G.lie) (μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ), (∀ b, μ b ∈ G.lie) → piB S hG ΩD μ = μ → μ ≠ 0 → (SequenceIndex.pairB S N (Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD) (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)) (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)) (fun y => Ad (SFCov.uB S u y) (μ y))) (fun y => Ad (SFCov.uB S u y) (μ y))).im = 0 ∧ 0 < (SequenceIndex.pairB S N (Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD) (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)) (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)) (fun y => Ad (SFCov.uB S u y) (μ y))) (fun y => Ad (SFCov.uB S u y) (μ y))).re := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Mop_pos_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Ps_Dstar_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Ps_Dstar_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ (ν : Fin 4) (h : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (x : Site (SequenceAverages.N0 S)), hs (PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) (AdF1 u h)) x) ≤ (SequenceAverages.a0 S)⁻¹ * (ScalarHyp.CPg S N (dsf0 S) α₁ * ∑ x', ((S.L : ℝ) ^ (S.toDomSeq).sc (bc S.toDomSeq x'))⁻¹ * ((S.L : ℝ) ^ (4 * (S.toDomSeq).sc (bc S.toDomSeq x')))⁻¹ * Real.exp (-(7 / 32 * thetaB S N (dsf0 S) * S.dF (bc S.toDomSeq x) (bc S.toDomSeq x'))) * ∑ ν : Fin 4, hs ((AdF1 u h) ν x')) ∧ hs (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) (AdF1 u h))) x) ≤ ((SequenceAverages.a0 S) ^ 2)⁻¹ * (ScalarHyp.CPg S N (dsf0 S) α₁ * ((S.L : ℝ) ^ (S.toDomSeq).sc (bc S.toDomSeq x))⁻¹ * ∑ x', ((S.L : ℝ) ^ (S.toDomSeq).sc (bc S.toDomSeq x'))⁻¹ * ((S.L : ℝ) ^ (4 * (S.toDomSeq).sc (bc S.toDomSeq x')))⁻¹ * Real.exp (-(7 / 32 * thetaB S N (dsf0 S) * S.dF (bc S.toDomSeq x) (bc S.toDomSeq x'))) * ∑ μ : Fin 4, hs ((AdF1 u h) μ x')) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Ps_Dstar_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Ps_gradient_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Ps_gradient_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ (ν : Fin 4) (f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (x : Site (SequenceAverages.N0 S)), hs (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) ((cfgX (truncD S ΩD X)).gauge u) ν (PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u f)) x) ≤ (SequenceAverages.a0 S)⁻¹ * (ScalarHyp.CPg S N (dsf0 S) α₁ * ((S.L : ℝ) ^ (S.toDomSeq).sc (bc S.toDomSeq x))⁻¹ * ∑ x', ((S.L : ℝ) ^ (4 * (S.toDomSeq).sc (bc S.toDomSeq x')))⁻¹ * Real.exp (-(7 / 32 * thetaB S N (dsf0 S) * S.dF (bc S.toDomSeq x) (bc S.toDomSeq x'))) * hs ((AdF0 u f) x')) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Ps_gradient_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

set_option maxHeartbeats 6400000 in
/-- `Ps_kernel_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem Ps_kernel_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ (f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (x : Site (SequenceAverages.N0 S)), hs (PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u f) x) ≤ CPk S N (dsf0 S) * ∑ x', ((S.L : ℝ) ^ (4 * (S.toDomSeq).sc (bc S.toDomSeq x')))⁻¹ * Real.exp (-(7 / 32 * thetaB S N (dsf0 S) * S.dF (bc S.toDomSeq x) (bc S.toDomSeq x'))) * hs ((AdF0 u f) x') := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Ps_kernel_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

open scoped Classical in
set_option maxHeartbeats 6400000 in
/-- `blockInv_kernel_sfL` at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G`, for the transformed sources, with the same numbers. -/
theorem blockInv_kernel_sfG [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ (b b' : SequenceIndex.BPt S) (Z : Matrix (Fin N) (Fin N) ℂ), hs (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD) (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)) (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))) (fun y => Ad (SFCov.uB S u y) ((Pi.single b' Z : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ) y)) b) ≤ ((SequenceAverages.a0 S) ^ 4)⁻¹ * ((((S.L : ℝ) ^ (4 * (S.toDomSeq).sc (ptOfBP S b))) : ℝ)⁻¹ * (2 / ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 * Real.exp (-(min (1 / 64 * (dsf0 S)) (min (1 / 4 * (dsf0 S) / 2) (((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 * (1 / 4 * (dsf0 S)) / (6 * (kappaB S N (dsf0 S) + 1) * ((S.toContSeq).c1 (1 / 2) (1 / 8 * (dsf0 S)) + 1))))) * S.dF (ptOfBP S b) (ptOfBP S b')) * hs Z)) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := blockInv_kernel_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC0⟩ := cov0_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 (max m2 m3)), le_trans hm0 (le_max_left _ _), min a0 (min a1 (min a2 a3)),
    lt_min ha0 (lt_min ha1 (lt_min ha2 ha3)), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hm0' : m0 ≤ S.mM := le_trans (le_max_left _ _) hm
  have hm1' : m1 ≤ S.mM := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm2' : m2 ≤ S.mM := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hm3' : m3 ≤ S.mM := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have ha0' : α₁ ≤ a0 := hαa.trans (min_le_left _ _)
  have ha1' : α₁ ≤ a1 := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' : α₁ ≤ a2 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha3' : α₁ ≤ a3 := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hU : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨hGp, hPs, -, hBl⟩ := hC0 S hS hm1' hR X α₁ ΩD hwide hXr hα0 ha1' hXc u huc hu2 1 ΩD
  obtain ⟨hDP, hMop⟩ := hC2 S hS hm3' hR X α₁ ΩD hwide hXr hα0 ha3' hXc u huc hu2 1 ΩD
  have hDP' := fun lam => LinearMap.congr_fun hDP lam
  have hMop' := fun μ => LinearMap.congr_fun hMop μ
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SFCov.AdLB_apply] at hDP' hMop'
  have hDP0 : ∀ lam, SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 (AdF0 u lam) = AdF0 u (SequenceOperators.DeltaP S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) := fun lam => LinearMap.congr_fun hDP lam
  have hlie : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), Ad (u x) Z ∈ G.lie ↔ Z ∈ G.lie := fun x Z => Ad_mem_lie_iff (huG x) Z
  obtain ⟨hGs, hDA⟩ := hC1 S hS hm2' hR X α₁ ΩD hwide hXr hα0 ha2' hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hGp' : ∀ lam, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hGp
  have hPs' : ∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) := hPs
  have hGs2 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => AdF0 u (g μ)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hBl' : ∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ,
      CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u)))
        (fun y => Ad (SFCov.uB S u y) (μ y)) =
      fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))
        μ y) := hBl
  have hs2u : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad (u x) Z) = hs2 Z := fun x Z => hs2_Ad_unitary (hU x) Z
  have hsu : ∀ x (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (u x) Z) = hs Z := fun x Z => hs_Ad_unitary (hU x) Z
  have hsB : ∀ b (Z : Matrix (Fin N) (Fin N) ℂ), hs (Ad (SFCov.uB S u b) Z) = hs Z := fun b Z =>
    hs_Ad_unitary (hU _) Z
  have nsqu : ∀ {m : ℕ} x (w : Fin m → Matrix (Fin N) (Fin N) ℂ), nsq (fun k => Ad (u x) (w k)) = nsq w :=
    fun x w => nsq_Ad_unitary (hU x) w
  have hGs3 : ∀ g : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, GsD S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => Ad (u x) (g μ x)) =
      AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') g) := hGs
  have hDA' := fun A => LinearMap.congr_fun hDA A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hDA'
  simp only [hGp', hPs', hGp, hPs, hDP', hDP0, hMop', hDA', hlie, pairForm0_AdF0, pairForm1_AdF1, pairB_Ad, hGs, hGs2, hGs3, hBl', Ad_sum_rev, DsUc_gauge, DsUc_gauge0, DsUc_gauge_zero, AdF1_app, AdF0_app, Dfw_gauge, Dbw_gauge, Lap_gauge,
    Dfw_gauge', Dbw_gauge', Lap_gauge', Ds1_gauge',
    SequenceOperators.Ds1L_apply, Ds1_gauge, AdF0_sum, smul_Ad', hs2u, hsu, hsB, nsqu,
    holderNorm_gauge_unitary _ _ _ u hU]
  exact @hT S hS hm0' hR X α₁ ΩD hwide hXr hα0 ha0' hXc

end SFBounds
end CoreLean

end
