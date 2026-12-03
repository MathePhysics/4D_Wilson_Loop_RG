import CoreLean.WalkClippedVectorKernel
import CoreLean.WalkVectorDirichlet
import CoreLean.SFAssemblyDir

/-! Positivity of the clipped vector Green operators at a real gauge field. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SFBounds SFBox SFCov CompressedInverse SequenceOperators
  SequenceAverages ConcretePairing PairConcrete
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option maxRecDepth 4300 in
set_option maxHeartbeats 3900000 in
-- Locality, covariance and the small-field estimate share the clipped sequence.
/-- At a real gauge field the clipped vector inverse preserves the real
Lie algebra and is positive on the retained real bond forms. -/
theorem clipped_cube_vector_real_positive (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a : ℝ, 0 < a ∧
      ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), 2 ≤ e → m₀ ≤ m' →
        21 * L ≤ S.L ^ (e - m') →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
          ∀ (α : ℝ), 0 ≤ α → α ≤ 1 / 32 → 18 * (S.L : ℝ) ^ 2 * α ≤ a →
            ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
              SmallOn G S q.1 (tcube S q.1 (cubeC (S := S) hM hR (q := q)) 5) U α 0 →
              let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
              let D := scalarCubeDir (S := S) hM hR hme heM hD q
              let K := vectorCubeGreen hM hR hme heM hD hG U q
              ∀ J : Form1 N (SequenceAverages.N0 S), piF1 hG D J = J →
                (∀ i x, J i x ∈ G.lie) →
                (∀ i x, K J i x ∈ G.lie) ∧
                (J ≠ 0 → 0 < (pairForm1 (aC T) (K J) J).re) := by
  classical
  obtain ⟨mP, hmP, aP, haP, hPos⟩ := DeltaA_Gs_pos_sfD G hGc hG (NeZero.pos N) hconn L hL
  obtain ⟨mC, _, aC₀, haC₀, hCov⟩ := cov1_sfL G hGc hG (NeZero.pos N) hconn L hL
  obtain ⟨r, hr, hLog⟩ := exp_lie_of_mem G hGc
  refine ⟨max mP mC, hmP.trans (le_max_left _ _), min r (min aP aC₀), lt_min hr (lt_min haP haC₀), ?_⟩
  intro S hSL hM hR e m' hme heM he hm hRe ΩD hD hWide U hU α hα hα₀ hSmall q hq hsmall
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let D := scalarCubeDir (S := S) hM hR hme heM hD q
  let b := 18 * (S.L : ℝ) ^ 2 * α
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  obtain ⟨hW, B, u, hu, hBc, hReg, hAgree⟩ :=
    clipped_cube_data_of_agree hM hR hme heM hD G hG hWide he hq U U (fun _ _ _ => rfl)
      hα le_rfl (by simpa only [add_zero] using hα₀) hsmall
  rw [add_zero] at hReg
  let X := truncD T D B
  let V := cfgX X
  let ha := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne'
  have hEq (i : Fin 4) (x : Site (SequenceAverages.N0 T)) (hx : x ∈ nearD T D) :
      U i x = V.gauge u i x := by
    rw [hAgree i x hx]
    have ht : truncD T D B i x = B i x := truncD_of_mem hx
    exact congrArg (fun Y : Mat => u x * expU (Complex.I • Y) *
      (u (x + unit (SequenceAverages.N0 T) i))⁻¹) ht.symm
  have hR' : 21 * L ≤ T.R := hRe
  have hT' : T.L = L := hSL
  have hM' : 2 ≤ T.mM := hmP.trans ((le_max_left _ _).trans hm)
  have hRM : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have hR₂ : 2 * T.L ≤ T.R := by omega
    exact_mod_cast hR₂.trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  have hXr (i : Fin 4) (x : Site (SequenceAverages.N0 T)) : X i x ∈ G.lie := by
    by_cases hx : x ∈ nearD T D
    swap
    · change truncD T D B i x ∈ G.lie
      rw [show truncD T D B i x = 0 from truncD_of_not_mem hx]
      exact G.zero_mem_lie
    have hΩ (z : Site (SequenceAverages.N0 T)) : T.ef z ∈ T.Ω 0 := by rw [T.Ω_zero]; trivial
    have hB := hReg.hA 0 x i hx (hΩ x) (hΩ (x + unit _ i))
    rw [pow_zero, inv_one, mul_one] at hB
    have hV : V i x = (u x)⁻¹ * U i x * u (x + unit _ i) := by
      have he := hEq i x hx
      change U i x = u x * V i x * (u (x + unit (SequenceAverages.N0 T) i))⁻¹ at he
      let g := u (x + unit (SequenceAverages.N0 T) i)
      change U i x = u x * V i x * g⁻¹ at he
      change V i x = (u x)⁻¹ * U i x * g
      rw [he]
      group
    apply hLog
    · change ‖truncD T D B i x‖ ≤ r
      rw [show truncD T D B i x = B i x from truncD_of_mem hx]
      exact hB.trans (hSmall.trans (min_le_left _ _))
    · change V i x ∈ G.carrier
      rw [hV]
      exact G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem (hu x)) (hU i x)) (hu (x + unit _ i))
  have hX := regField_truncD (fun x hx => (hW.hwide x hx).1) hReg hb
  have huC (x) : u x ∈ G.complexified :=
    AverageHolo.carrier_le_complexified G hGc hconn (hu x)
  have hu₂ (x) (Z : Mat) : ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := by
    rw [SupportCont.opNorm_Ad_unitary (G.unitary _ (hu x))]
    linarith only [norm_nonneg Z]
  have hCov' := (hCov T hT' ((le_max_right _ _).trans hm) hR' B b D hW.hwide
    hReg hb (hSmall.trans ((min_le_right r (min aP aC₀)).trans (min_le_right aP aC₀)))
    hBc u huC hu₂ 1 D ha).2
  let P := piF1 hG D
  let K : Module.End ℂ (Form1 N (SequenceAverages.N0 T)) :=
    vectorCubeGreen hM hR hme heM hD hG U q
  let Kx := GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D ha
  let Ku := GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) (V.gauge u) 1 D ha
  have hK : K = Ku := by
    have hOp : vectorCubeOp hM hR hme heM hD hG U q =
        DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D ha := by
      unfold vectorCubeOp
      exact dite_eq_left hq
    change cinv P (vectorCubeOp hM hR hme heM hD hG U q) = Ku
    rw [hOp]
    exact GsD_frame hG T hRM (hn_of_mM T hM') hW hEq 1 ha
  have hGauge (J : Form1 N (SequenceAverages.N0 T)) : Ku (AdF1 u J) = AdF1 u (Kx J) :=
    SFCov.cinv_conj P _ _ (AdL1 T u) (AdL1 T (fun x => (u x)⁻¹))
      (AdL1_mul_inv T u) (AdL1_inv_mul T u) (piF1_AdL1 T hG D u huC) hCov' J
  change ∀ J : Form1 N (SequenceAverages.N0 T), P J = J → (∀ i x, J i x ∈ G.lie) →
    (∀ i x, K J i x ∈ G.lie) ∧ (J ≠ 0 → 0 < (pairForm1 (aC T) (K J) J).re)
  intro J hJ hJr
  by_cases hJ0 : J = 0
  · refine ⟨?_, fun h => (h hJ0).elim⟩
    rw [hJ0, map_zero]
    exact fun _ _ => G.zero_mem_lie
  let J₀ := AdF1 (fun x => (u x)⁻¹) J
  have hInv : AdF1 u J₀ = J := AdF1_inv_cancel u J
  have hJ₀ : J₀ ≠ 0 := fun h => hJ0 (by
    rw [← hInv, h]
    exact map_zero (AdL1 T u))
  have hJ₀R (i x) : J₀ i x ∈ G.lie :=
    GaugeGroup.Ad_mem_lie (G.carrier.inv_mem (hu x)) (hJr i x)
  have hPJ₀ : P J₀ = J₀ := by
    have heq := LinearMap.congr_fun
      (piF1_AdL1 T hG D (fun x => (u x)⁻¹) (fun x => G.complexified.inv_mem (huC x))) J
    change P J₀ = AdF1 (fun x => (u x)⁻¹) (P J) at heq
    rwa [hJ] at heq
  obtain ⟨_, hReal, _, hPositive⟩ := hPos T hT' ((le_max_left _ _).trans hm) hR' X b hX hb
    (hSmall.trans ((min_le_right r (min aP aC₀)).trans (min_le_left aP aC₀)))
    (fun i x => GaugeGroup.lie_subset_lieC (hXr i x)) D hW.hwide hXr J₀ hJ₀R hPJ₀ hJ₀
  have hKJ : K J = AdF1 u (Kx J₀) := by
    have he : K J = Ku J := LinearMap.congr_fun hK J
    have huJ : Ku J = Ku (AdF1 u J₀) := congrArg Ku hInv.symm
    exact he.trans (huJ.trans (hGauge J₀))
  refine ⟨?_, ?_⟩
  · rw [hKJ]
    exact fun i x => GaugeGroup.Ad_mem_lie (hu x) (hReal i x)
  · intro _
    have hp := pairForm1_AdF1 (aC T) u (Kx J₀) J₀
    rw [hInv, ← hKJ] at hp
    exact lt_of_lt_of_eq hPositive (congrArg Complex.re hp).symm

end CoreLean.WalkLocal
