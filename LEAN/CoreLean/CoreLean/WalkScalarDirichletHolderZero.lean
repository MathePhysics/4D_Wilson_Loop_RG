import CoreLean.WalkScalarDirichletMixedHolderOutput
import CoreLean.WalkScalarDirichletFirstHolder
import CoreLean.WalksGL1

/-! The transported Hölder seminorm at exponent zero. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {T : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 T)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option maxHeartbeats 1350000 in
-- The frame transfer is valid at exponent zero, and the trivial transport is the identity.
/-- At exponent zero a pointwise bound on the enlarged output block controls
the transported seminorm of the localized output. -/
theorem clipped_scalar_output_holder_zero (D : Set Fine) (hW : WideDom T D)
    (U : Config N (SequenceAverages.N0 T)) {α δ : ℝ} (F : ClippedScalarFrame T D U α δ)
    (hbond : ∀ μ z, z ∈ nearD T D →
      U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (y : Bp T) (hyD : y.1 ∈ D) (hSize : 2 * T.L ^ T.toDomSeq.sc y.1 < SequenceAverages.N0 T)
    (v : Fine → Mat) (ζ : Fine → ℝ) {A I : ℝ} (hA : 0 ≤ A) (hI : 0 ≤ I)
    (hv : ∀ x, Blocks.dinf x y.1 < T.L ^ T.toDomSeq.sc y.1 → ‖v x‖ ≤ A)
    (hζ : ∀ x, T.L ^ T.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1 → ζ x = 0)
    (hζI : ∀ x, |ζ x| ≤ I) :
    Transports.holderNorm T.L (T.toDomSeq.sc y.1) U 0
      (fun (_ : Unit) x => (ζ x : ℂ) • v x) ≤ (1 + 12 * T.L * α) * (2 * (I * A)) := by
  let w (x : Fine) := Ad (F.gauge x)⁻¹ ((ζ x : ℂ) • v x)
  have hw0 (x : Fine) (hx : T.L ^ T.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1) : w x = 0 := by
    simp [w, hζ x hx, Ad]
  have hwb (x : Fine) : ‖w x‖ ≤ I * A := by
    by_cases hx : Blocks.dinf x y.1 < T.L ^ T.toDomSeq.sc y.1
    · rw [show w x = Ad (F.gauge x)⁻¹ ((ζ x : ℂ) • v x) from rfl,
        SupportCont.opNorm_Ad_unitary (SupportCont.unitary_inv (F.unitary x)), norm_smul,
        Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hζI x) (hv x hx) (norm_nonneg _) hI
    · rw [hw0 x (le_of_not_gt hx), norm_zero]
      exact mul_nonneg hI hA
  have hH : Transports.holderNorm T.L (T.toDomSeq.sc y.1) SmallPlaquettes.triv 0 (fun (_ : Unit) => w) ≤
      2 * (I * A) := by
    refine (Transports.holderNorm_le_iff (by positivity)).2 fun i x x' path hne hd hp => ?_
    rw [neg_zero, Real.rpow_zero, one_mul, SFBounds.hol_triv, Ad_one]
    exact (norm_sub_le _ _).trans ((add_le_add (hwb x') (hwb x)).trans_eq (by ring))
  have hb := clipped_scalar_output_holder_from_frame (T := T) D hW U F hbond y hyD hSize
    (β := 0) le_rfl zero_le_one w hw0 hH
  have he : (fun (_ : Unit) x => Ad (F.gauge x) (w x)) = (fun (_ : Unit) x => (ζ x : ℂ) • v x) := by
    funext _ x
    simpa only [inv_inv] using Ad_inv_Ad (F.gauge x)⁻¹ ((ζ x : ℂ) • v x)
  rwa [he] at hb

omit [NeZero N] in
/-- A pointwise walk profile at block centres gives a pointwise bound on the
enlarged output block. A shift of the starting point costs its weighted distance. -/
theorem walk_pointwise_on_enlarged_block (S : SeqDom)
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {Cube : Type*} (pts : Cube → Finset (Bp S)) (l : List Cube) (y y' : Bp S)
    (v : Site (SequenceAverages.N0 S) → Mat) (o : ℕ) {K ρ Dω : ℝ} (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hDω : WalksG.IsLow pts (fun x z => S.dF x.1 z.1) l y y' Dω)
    (h : ∀ (z : Bp S) (D' : ℝ), WalksG.IsLow pts (fun x w => S.dF x.1 w.1) l z y' D' →
      nrmB S v z ≤ K * ((S.L : ℝ) ^ S.toDomSeq.sc z.1) ^ o * Real.exp (-(ρ * D'))) :
    ∀ x : Site (SequenceAverages.N0 S), Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 →
      ‖v x‖ ≤ K * ((S.L : ℝ) * (S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ o *
        Real.exp (ρ * (8 * (S.L : ℝ) ^ 2 + 2)) * Real.exp (-(ρ * Dω)) := by
  classical
  intro x hx
  let z : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let d (x z : Bp S) := S.dF x.1 z.1
  have hxR : (Blocks.dinf x y.1 : ℝ) < (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by exact_mod_cast hx
  have hNear : z.1 ∈ nearB S y.1 := Finset.mem_filter.2
    ⟨z.2, x, mem_blk_bc S x, by linarith only [hxR, show (0 : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc y.1 by positivity]⟩
  have hd : d z y ≤ 8 * (S.L : ℝ) ^ 2 + 2 := dF_nearB S hRM hNear
  have hsc : S.toDomSeq.sc z.1 ≤ S.toDomSeq.sc y.1 + 1 := by
    change S.toDomSeq.sc (bc S.toDomSeq x) ≤ _
    rw [sc_bc]
    exact (near_scale_two S hRM (y' := y.1) (z := x) (by
      linarith only [hxR, show (0 : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc y.1 by positivity])).2
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hpow : (S.L : ℝ) ^ S.toDomSeq.sc z.1 ≤ (S.L : ℝ) * (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ hL hsc
  have hShift : WalksG.IsLow pts d l z y' (Dω - d z y) := by
    cases l with
    | nil =>
      change Dω ≤ d y y' at hDω
      change Dω - d z y ≤ d z y'
      have htri : d y y' ≤ d z y + d z y' := by
        dsimp only [d]
        rw [S.dF_comm z.1 y.1]
        exact S.dF_triangle y.1 z.1 y'.1
      linarith only [hDω, htri]
    | cons r rest =>
      intro w hw
      have htri : d y w ≤ d z y + d z w := by
        dsimp only [d]
        rw [S.dF_comm z.1 y.1]
        exact S.dF_triangle y.1 z.1 w.1
      exact WalksG.IsLow_mono pts d rest w y' (by linarith only [htri]) (hDω w hw)
  have hpow' := pow_le_pow_left₀ (by positivity : 0 ≤ (S.L : ℝ) ^ S.toDomSeq.sc z.1) hpow o
  have hdec : Real.exp (-(ρ * (Dω - d z y))) ≤
      Real.exp (ρ * (8 * (S.L : ℝ) ^ 2 + 2)) * Real.exp (-(ρ * Dω)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith only [mul_le_mul_of_nonneg_left hd hρ])
  refine (norm_le_nrmB v z (mem_blk_bc S x)).trans ((h z _ hShift).trans ?_)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hpow' hK) hdec (Real.exp_pos _).le (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 1850000 in
-- The cube maps the ambient output centre to a retained local centre with the same scale.
/-- Lift a scalar walk pointwise bound to the zero-exponent local Hölder bound
at a retained output block. -/
theorem scalar_dirichlet_walk_holder_zero_of_profile {S : SeqDom}
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (hM₃ : 3 ≤ S.mM) {q : (WalkBridge.toScales S hM hR).Idx}
    (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (U : Config N (SequenceAverages.N0 S)) {α δ : ℝ}
    (F : ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U α δ)
    (hW : WideDom (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q))
    (hbond : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ μ z, z ∈ nearD T D → U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (l : List (WalkBridge.toScales S hM hR).Idx) (y y' : Bp S) (hy : y.1 ∈ ptsQt hM hR (q := q))
    (hyD : S.ef y.1 ∈ ΩD) (hSize : 2 * S.L ^ S.toDomSeq.sc y.1 < SequenceAverages.N0 S)
    (v : Site (SequenceAverages.N0 S) → Mat) (ζ : Site (SequenceAverages.N0 S) → ℝ)
    {I K ρ Dω : ℝ} (hI : 0 ≤ I) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (o : ℕ)
    (hζ : ∀ x, S.L ^ S.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1 → ζ x = 0) (hζI : ∀ x, |ζ x| ≤ I)
    (hDω : WalksG.IsLow (ptsB hM hR) (fun (x z : Bp S) => S.dF x.1 z.1) l y y' Dω)
    (h : ∀ (z : Bp S) (D' : ℝ), WalksG.IsLow (ptsB hM hR) (fun (x w : Bp S) => S.dF x.1 w.1) l z y' D' →
      nrmB S v z ≤ K * ((S.L : ℝ) ^ S.toDomSeq.sc z.1) ^ o * Real.exp (-(ρ * D'))) :
    Transports.holderNorm S.L (S.toDomSeq.sc y.1) U 0 (fun (_ : Unit) x => (ζ x : ℂ) • v x) ≤
      (1 + 12 * S.L * α) * (2 * (I * (K * ((S.L : ℝ) * (S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ o *
        Real.exp (ρ * (8 * (S.L : ℝ) ^ 2 + 2)) * Real.exp (-(ρ * Dω))))) := by
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let D : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
  obtain ⟨hyT, hsy⟩ := ptsQt_T hM hR hqt hme heM hM₃ hy
  let z : Bp T := ⟨y.1, hyT⟩
  have hzD : z.1 ∈ D := by
    change y.1 ∈ scalarCubeDir (S := S) hM hR hme heM hD q
    simp only [scalarCubeDir, dite_eq_left hq, Set.mem_inter_iff]
    refine ⟨hyD, ptsQt_cubeD hM hR hqt hme heM hM₃ hy ?_⟩
    rw [dinf_self'' S, Nat.cast_zero]
    positivity
  have hsc : T.toDomSeq.sc z.1 = S.toDomSeq.sc y.1 := hsy
  have hTL : T.L = S.L := rfl
  have hSizeT : 2 * T.L ^ T.toDomSeq.sc z.1 < SequenceAverages.N0 T := by
    rw [hsc, hTL]
    exact hSize
  have hb := walk_pointwise_on_enlarged_block S hRM (ptsB hM hR) l y y' v o hK hρ hDω h
  have hbT := clipped_scalar_output_holder_zero (T := T) D hW U F hbond z hzD hSizeT v ζ
    (by positivity) hI (fun x hx => hb x (by rwa [hTL, hsc] at hx))
    (fun x hx => hζ x (by rwa [hTL, hsc] at hx)) hζI
  rwa [hsc, hTL] at hbT

omit [NeZero N] in
/-- Every output centre outside a wide Dirichlet domain is at the fine scale. -/
lemma scale_zero_of_outside_wide (D : Set Fine) (hW : WideDom T D) (y : Fine) (hy : y ∉ D) :
    T.toDomSeq.sc y = 0 := by
  by_contra h
  have hsc : 1 ≤ T.toDomSeq.sc y := by omega
  exact hy (hW y y (T.toDomSeq.Ω_anti hsc (T.ef_mem_sc y)) (by rw [dinf_self'' T]; omega))

omit [NeZero N] in
/-- The transported seminorm at the fine scale of a field supported at one
site is controlled by the bond transport bound and its value there. -/
theorem holder_fine_single_site (U : Config N (SequenceAverages.N0 T))
    {B : ℝ} (hB : 1 ≤ B) (hU : ∀ (bd : Bond (SequenceAverages.N0 T)) (W : Mat),
      ‖Ad (U.val bd) W‖ ≤ B * ‖W‖) (y : Fine) (v : Fine → Mat) (hv : ∀ x ≠ y, v x = 0) (β : ℝ) :
    Transports.holderNorm T.L 0 U β (fun (_ : Unit) => v) ≤ B * ‖v y‖ := by
  refine (Transports.holderNorm_le_iff (mul_nonneg (zero_le_one.trans hB) (norm_nonneg _))).2 ?_
  intro i x x' path hne hd hp
  have hd₁ : Blocks.d1 x x' = 1 := by
    rw [pow_zero] at hd
    have := Transports.d1_pos hne
    omega
  have hlen : path.length = 1 := hp.2.2.trans hd₁
  obtain ⟨bd, rfl⟩ := List.length_eq_one_iff.1 hlen
  simp only [hd₁, Nat.cast_one, pow_zero, div_one, Real.one_rpow, one_mul, Config.hol, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  by_cases hx' : x' = y
  · subst x'
    rw [hv x hne, sub_zero]
    exact hU bd (v y)
  · rw [hv x' hx']
    simp only [Ad, mul_zero, zero_mul, zero_sub, norm_neg]
    by_cases hx : x = y
    · rw [hx]
      exact le_mul_of_one_le_left (norm_nonneg _) hB
    · rw [hv x hx, norm_zero]
      exact mul_nonneg (zero_le_one.trans hB) (norm_nonneg _)

omit [NeZero N] in
/-- Outside the wide domain the localized Hölder bound reduces to the
pointwise bound at the fine-scale output centre. -/
theorem scalar_holder_outside_wide (D : Set Fine) (hW : WideDom T D)
    (U : Config N (SequenceAverages.N0 T)) {B : ℝ} (hB : 1 ≤ B)
    (hU : ∀ (bd : Bond (SequenceAverages.N0 T)) (W : Mat), ‖Ad (U.val bd) W‖ ≤ B * ‖W‖)
    (y : Bp T) (hy : y.1 ∉ D) (v : Fine → Mat) (β : ℝ) (ζ : Fine → ℝ)
    {I : ℝ} (hζI : |ζ y.1| ≤ I)
    (hζs : ∀ x, T.L ^ T.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1 → ζ x = 0) :
    Transports.holderNorm T.L (T.toDomSeq.sc y.1) U β
      (fun (_ : Unit) x => (ζ x : ℂ) • v x) ≤ B * I * ‖v y.1‖ := by
  have hj : T.toDomSeq.sc y.1 = 0 := scale_zero_of_outside_wide D hW y.1 hy
  let w (x : Fine) := (ζ x : ℂ) • v x
  have hw (x : Fine) (hx : x ≠ y.1) : w x = 0 := by
    have hx' : 1 ≤ Blocks.dinf x y.1 := Nat.pos_of_ne_zero fun h => hx (eq_of_dinf_zero T h)
    have hζ : ζ x = 0 := hζs x (by rwa [hj, pow_zero])
    rw [show w x = (ζ x : ℂ) • v x from rfl, hζ, Complex.ofReal_zero, zero_smul]
  change Transports.holderNorm T.L (T.toDomSeq.sc y.1) U β (fun (_ : Unit) => w) ≤ _
  rw [hj]
  refine (holder_fine_single_site U hB hU y.1 w hw β).trans ?_
  change B * ‖(ζ y.1 : ℂ) • v y.1‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hζI (norm_nonneg _)) (zero_le_one.trans hB)

set_option maxHeartbeats 2650000 in
-- One profile covers both the plain and differentiated sources of the walk.
/-- The pointwise walk bounds imply the localized Hölder bounds at exponent
zero and at output blocks outside the wide domain. -/
theorem scalar_dirichlet_walk_holder_of_pointwise {S : SeqDom}
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (hM₃ : 3 ≤ S.mM) {q : (WalkBridge.toScales S hM hR).Idx}
    (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (U : Config N (SequenceAverages.N0 S)) {α δ B : ℝ} (hB : 1 ≤ B)
    (hU : ∀ (bd : Bond (SequenceAverages.N0 S)) (W : Mat), ‖Ad (U.val bd) W‖ ≤ B * ‖W‖)
    (F : ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U α δ)
    (hW : WideDom (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q))
    (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (hbond : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ μ z, z ∈ nearD T D → U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (l : List (WalkBridge.toScales S hM hR).Idx) (y y' : Bp S)
    (hSize : 2 * S.L ^ S.toDomSeq.sc y.1 < SequenceAverages.N0 S)
    {β : ℝ} (hβ : β = 0 ∨ S.ef y.1 ∉ ΩD)
    (b : Bool) (κ : Fin 4) (f : Site (SequenceAverages.N0 S) → Mat)
    (ζ : Site (SequenceAverages.N0 S) → ℝ) {I K ρ Dω : ℝ} (hI : 0 ≤ I) (hK : 0 ≤ K)
    (hρ : 0 ≤ ρ) (o : ℕ)
    (hζ : ∀ x, S.L ^ S.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1 → ζ x = 0) (hζI : ∀ x, |ζ x| ≤ I)
    (hDω : WalksG.IsLow (ptsB hM hR) (fun (x z : Bp S) => S.dF x.1 z.1) l y y' Dω) :
    let H := hCDir (N := N) S hM hR hD
    let G := fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
      (scalarCubeOp hM hR hme heM hD U r)
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    let v := Dd b U κ (WalksG.walkTerm Δ H G q l f)
    (∀ (z : Bp S) (D' : ℝ), WalksG.IsLow (ptsB hM hR) (fun (x w : Bp S) => S.dF x.1 w.1) l z y' D' →
      nrmB S v z ≤ K * ((S.L : ℝ) ^ S.toDomSeq.sc z.1) ^ o * Real.exp (-(ρ * D'))) →
    Transports.holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • v x) ≤
      max (B * I) ((1 + 12 * S.L * α) * (2 * I) * (S.L : ℝ) ^ o * Real.exp (ρ * (8 * (S.L : ℝ) ^ 2 + 2))) *
        (K * ((S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ o * Real.exp (-(ρ * Dω))) := by
  classical
  intro H G Δ v h
  let C₀ := (1 + 12 * S.L * α) * (2 * I) * (S.L : ℝ) ^ o * Real.exp (ρ * (8 * (S.L : ℝ) ^ 2 + 2))
  let R := K * ((S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ o * Real.exp (-(ρ * Dω))
  have hR₀ : 0 ≤ R := by dsimp only [R]; positivity
  have hC : 0 ≤ max (B * I) C₀ := (mul_nonneg (zero_le_one.trans hB) hI).trans (le_max_left _ _)
  change _ ≤ max (B * I) C₀ * R
  by_cases hyD : S.ef y.1 ∈ ΩD
  swap
  · have hb := scalar_holder_outside_wide (T := S) (S.ef ⁻¹' ΩD) hWide U hB hU y hyD v β ζ (hζI _) hζ
    have hpoint : ‖v y.1‖ ≤ R := by
      have hyb : y.1 ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 := by
        have hh := mem_blk_bc S y.1
        have hj := scale_zero_of_outside_wide (T := S) (S.ef ⁻¹' ΩD) hWide y.1 hyD
        have he : bc S.toDomSeq y.1 = y.1 := by
          change Blocks.cen S.L (S.toDomSeq.sc y.1) y.1 = y.1
          rw [hj]
          exact cen_zero S _
        rwa [he] at hh
      exact (norm_le_nrmB v y hyb).trans (h y Dω hDω)
    exact hb.trans (mul_le_mul (le_max_left _ _) hpoint (norm_nonneg _) hC)
  have he : β = 0 := hβ.resolve_right (fun h' => h' hyD)
  subst β
  by_cases hy : y.1 ∈ ptsQt hM hR (q := q)
  · have hCoeff : (1 + 12 * S.L * α) * (2 * (I * (K * ((S.L : ℝ) * (S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ o *
        Real.exp (ρ * (8 * (S.L : ℝ) ^ 2 + 2)) * Real.exp (-(ρ * Dω))))) = C₀ * R := by
      dsimp only [C₀, R]
      rw [mul_pow]
      ring
    have hb := scalar_dirichlet_walk_holder_zero_of_profile (S := S) hM hR hme heM hD hM₃ hq U F hW hbond hRM
      l y y' hy hyD hSize v ζ hI hK hρ o hζ hζI hDω h
    exact (hb.trans_eq hCoeff).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hR₀)
  · have hb := scalar_dirichlet_walk_holder_outside_first hM hR hme heM hD U q l y hy b κ f 0 ζ
      (fun x hx => hζ x (by exact_mod_cast hx))
    change Transports.holderNorm S.L (S.toDomSeq.sc y.1) U 0 (fun (_ : Unit) x => (ζ x : ℂ) • v x) = 0 at hb
    exact hb.trans_le (mul_nonneg hC hR₀)

end CoreLean.WalkLocal
