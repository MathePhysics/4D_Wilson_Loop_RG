module

public import CoreLean.WalkVectorDirichletWideKernel
public import CoreLean.WalkVectorDirichletWideL2Kernel
public import CoreLean.WalkDirichletWideHolderTransport
public import CoreLean.WalkScalarDirichletHolderAll

@[expose] public section

/-! Scalar walk frames and transports on the common retained configuration. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  CompressedInverse Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The geometric and frame estimates used by the scalar walk bounds. -/
structure RetainedScalarWalkData (S : SeqDom)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (V : Config N (SequenceAverages.N0 S)) (α : ℝ) : Prop where
  strength_nonneg : 0 ≤ α
  strength_le : α ≤ 1
  cubes : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := scalarCubeDir (S := S) hM hR hme heM hD q
    WideDom T D ∧
      IsUnit (ckern (piD D) (scalarCubeOp hM hR hme heM hD V q)) ∧
      ∃ F : ClippedScalarFrame T D V α (dsf0 S), ∀ μ x, x ∈ nearD T D →
        V μ x = (cfgX (truncD T D F.field)).gauge F.gauge μ x
  bond : ∀ (bd : Bond (SequenceAverages.N0 S)) (Z : Mat), ‖Ad (V.val bd) Z‖ ≤ 2 * ‖Z‖
  bond_hs : ∀ μ x (Z : Mat), hs (Ad (V μ x) Z) ≤ 2 * hs Z
  transport : ∀ (y : Bp S) (x z : Site (SequenceAverages.N0 S)) (path : List (Bond (SequenceAverages.N0 S))),
    Blocks.d1 x z ≤ S.L ^ S.toDomSeq.sc y.1 → IsShortest x z path →
    (Blocks.dinf z y.1 : ℝ) < aB S y → ∀ Z : Mat, ‖Ad (V.hol path) Z‖ ≤ 2 * ‖Z‖
  fine_size : ∀ y : Bp S, 2 * S.L ^ S.toDomSeq.sc y.1 < SequenceAverages.N0 S
  region_size : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  summation_size : S.toContSeq.r1 (3 / 8) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
/-- Wide boundary regularity gives the scalar clipped frames, the bond and
shortest-path transports, and the common geometric estimates for the
pointwise, Hölder, and (L^2) scalar walks. -/
theorem retained_scalar_walk_data_of_boundary (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ m_w : ℕ, 2 ≤ m₀ ∧ 3 ≤ m_w ∧ ∃ a_w : ℝ, 0 < a_w ∧ a_w ≤ 1 / (32 * (L : ℝ)) ∧
      ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → m_w ≤ S.mM →
        21 * L ≤ S.L ^ (e - m') →
        21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
        ∀ (U₀ : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
          LatticeKappa.IsGField G U₀ →
          S.toDomSeq.RegWide G S.mM U₀ α₀ (dirichletRegularSites S ΩD) →
        ∀ (A : Form1 N (SequenceAverages.N0 S)),
          (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
        ∀ α₁ : ℝ, 0 ≤ α₁ → RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U₀ A α₁ →
        ∀ U : Config N (SequenceAverages.N0 S),
          (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = expU (Complex.I • A μ x) * U₀ μ x) →
          (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a_w →
          let V : Config N (SequenceAverages.N0 S) :=
            fun μ x => expU (Complex.I • truncD S (S.ef ⁻¹' ΩD) A μ x) * U₀ μ x
          ∃ α : ℝ, RetainedScalarWalkData S hM hR hme heM hD V α := by
  obtain ⟨m₀, hm₀, a, ha, hF⟩ := clipped_scalar_frame_and_bonds G hGc hG hconn L hL
  let Amax := min 1 a
  let D := 20 * (L : ℝ) ^ 3
  let aF := min ((1 / 32) / D) (Amax / (18 * (L : ℝ) ^ 2 * D))
  let aT := 1 / (32 * (L : ℝ))
  have hLp : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hL₁ : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  have haF : 0 < aF := by dsimp only [aF, Amax, D]; positivity
  have haT : 0 < aT := by dsimp only [aT]; positivity
  let aw := min aF aT
  let C := max (8 * (L : ℝ) ^ 2) (max 1 ((16 * Real.log L + 4) / ((3 / 8) * (1 / (128 * L)))))
  obtain ⟨mw₀, hmw₀⟩ := pow_unbounded_of_one_lt C hL₁
  let mw := max 3 mw₀
  refine ⟨m₀, mw, hm₀, le_max_left _ _, aw, lt_min haF haT, min_le_right _ _, ?_⟩
  intro S hSL hM hR e m' hme heM hTor he hm' hmw hRe hRM ΩD hD hW
    U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hSmall V'
  have hSmallF : (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤
      min ((1 / 32) / (20 * (S.L : ℝ) ^ 3)) (Amax / (18 * (S.L : ℝ) ^ 2 * (20 * (S.L : ℝ) ^ 3))) := by
    simpa only [aF, D, hSL] using hSmall.trans (min_le_left _ _)
  obtain ⟨V, hV, _, _, hAd, hβ₀, hβ₁, hβ, hα, hCube⟩ :=
    retained_vector_walk_frame_of_boundary G hGc hconn hM hR hTor hRM hD hW U₀ hU₀
      hα₀ hα₁ (lt_min one_pos ha) hreg A hAc hA U hU hSmallF
  change V = V' at hV
  subst V
  let β₀ := 20 * (S.L : ℝ) ^ (S.mM + 3) * α₀
  let β₁ := (S.L : ℝ) ^ 2 * α₁
  let α := 18 * (S.L : ℝ) ^ 2 * (β₀ + β₁)
  have hα₂ : 0 ≤ α := by dsimp only [α]; positivity
  have hα₃ : α ≤ 1 := hα.trans (min_le_left _ _)
  have hαa : α ≤ a := hα.trans (min_le_right _ _)
  have hb₀ : α₁ ≤ 1 / (32 * (S.L : ℝ)) := by
    rw [hSL]
    exact (le_add_of_nonneg_left (by positivity : 0 ≤ (S.L : ℝ) ^ S.mM * α₀)).trans
      (hSmall.trans (min_le_right _ _))
  have hLr : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have ha₁ : 32 * (S.L : ℝ) * α₁ ≤ 1 :=
    (mul_comm (32 * (S.L : ℝ)) α₁).le.trans ((le_div_iff₀ (mul_pos (by norm_num) hLr)).1 hb₀)
  have ha₁' : α₁ ≤ 1 / 32 := by
    have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have hh := mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ 32 * α₁ by positivity)
    linarith only [hh, ha₁]
  have hHS := retained_vector_hs_transport_truncD S G hW U₀ hU₀ A hα₁ ha₁' hA V' rfl
  have hM' : 1 ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hRM₃ : 3 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    refine le_trans ?_ hRM
    nlinarith only [mul_nonneg hLr.le (sub_nonneg.mpr hM'), hLr]
  have hPath := (retained_walk_transports_truncD G hM hR hme heM hD hW hRM₃
    (by simpa only [hSL] using hRe) U₀ hU₀ A hα₁ ha₁ hA).1
  have hMsize : C ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, hSL]
    exact hmw₀.le.trans ((pow_le_pow_right₀ hL₁.le ((le_max_right _ _).trans hmw)).trans
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast S.one_le_R)))
  have hR₈ : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    calc
      _ = 8 * (L : ℝ) ^ 2 := by rw [hSL]
      _ ≤ C := le_max_left _ _
      _ ≤ _ := hMsize
  have hs : S.toContSeq.r1 (3 / 8) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hcont : S.toContSeq.L = S.L := rfl
    calc
      _ = max 1 ((16 * Real.log L + 4) / ((3 / 8) * (1 / (128 * L)))) := by
        simp only [Summation.ContSeq.r1, dsf0, hcont, hSL]
      _ ≤ C := le_max_right _ _
      _ ≤ _ := hMsize
  have hPosTor : 0 < S.mT := by
    by_contra! hz
    have heq : S.mT = 0 := by omega
    rw [heq, pow_zero] at hTor
    have hnum : 1 ≤ S.L ^ S.mM := Nat.one_le_pow _ _ S.Lpos
    omega
  have hFine : 2 * S.L ^ S.k < SequenceAverages.N0 S := by
    rw [SequenceAverages.N0_eq]
    have hL2 := S.three_le_L
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by omega) (by omega)) (by norm_num)
  refine ⟨α, ⟨hα₂, hα₃, ?_, ?_, (fun μ x Z => (hHS μ x Z).1), ?_, ?_, hR₈, hs⟩⟩
  · intro q hq
    have hw := (clipped_cube_data_of_agree hM hR hme heM hD G hG hW he hq V' V'
      (fun _ _ _ => rfl) hβ₀ hβ₁ hβ (hCube q hq)).1
    exact ⟨hw, hF S hSL hM hR hme heM he hm' hRe hD hW V' V'
      (fun _ _ _ => rfl) β₀ β₁ hβ₀ hβ₁ hβ hαa q hq (hCube q hq)⟩
  · intro bd Z
    rcases bd with ⟨x, μ, s⟩
    cases s
    · exact (hAd μ (x - unit _ μ) Z).2
    · exact (hAd μ x Z).1
  · intro y x z path hd hp hz Z
    have hEnd : Blocks.dinf (pend x path) y.1 < S.L ^ S.toDomSeq.sc y.1 := by
      rw [hp.2.1]
      dsimp only [aB] at hz
      exact_mod_cast hz
    exact hPath y x path (Or.inr hEnd) hp.1 (hp.2.2.trans_le hd) Z
  · intro y
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right S.Lpos (S.toDomSeq.sc_le y.1))).trans_lt hFine

end CoreLean.WalkLocal
