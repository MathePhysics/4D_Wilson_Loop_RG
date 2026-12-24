module

public import CoreLean.RetainedWalkUnitsHolderInput
public import CoreLean.RetainedWalkUnitsCommutator

@[expose] public section

/-! Assemble the scalar transposed commutator factor in the block Hölder norm. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge SmallFieldBlocks SequenceAverages Transports SFBounds SequenceOperators PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "J" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

/-- The walk-factor Hölder norm is subadditive on a finite sum. -/
theorem walkUnitHolder_sum_le {ι : Type*} (U : Cfg) (y : Bp S) (β : ℝ) (s : Finset ι)
    (f : ι → J) : walkUnitHolder U y β (∑ i ∈ s, f i) ≤ ∑ i ∈ s, walkUnitHolder U y β (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, walkUnitHolder, norm_zero, add_zero]
    refine (holderNorm_le_iff (show (0 : ℝ) ≤ 0 from le_rfl)).mpr fun _ x x' γ _ _ _ => ?_
    simp [Ad]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (walkUnitHolder_add_le U y β _ _).trans (add_le_add le_rfl ih)

/-- Sum the eight signed responses and the value remainder at the
physical transposed commutator factor. -/
theorem retained_walk_unit_Ep_holder_of_source_bounds [NeZero N] (U : Cfg) (y : Bp S) (β : ℝ)
    (K : Module.End ℂ J) (ζ h : Fine → ℝ) (u : J) {A B : ℝ} :
    let H := hmulL h
    let Hζ := hmulL ζ
    let E := H * K * WalksG.Kp (DeltaP S (fun _ => True) logM U 1) H
    (∀ i : Fin 4, walkUnitHolder U y β
      (Hζ (H (K (Dbw (aC S) U i (fun z => walkCubeCutoffDifference false i h z • u z))))) ≤ A) →
    (∀ i : Fin 4, walkUnitHolder U y β
      (Hζ (H (K (Dfw (aC S) U i (fun z => walkCubeCutoffDifference true i h (z - unit _ i) • u z))))) ≤ A) →
    walkUnitHolder U y β (Hζ (H (K (walkUnitCommutatorRemainder U h u)))) ≤ B →
    walkUnitHolder U y β (Hζ (E u)) ≤ 8 * A + B := by
  intro H Hζ E hBack hFront hRemainder
  change walkUnitHolder U y β (Hζ (H (K (WalksG.Kp (DeltaP S (fun _ => True) logM U 1) H u)))) ≤ _
  rw [retained_walk_unit_scalar_commutator_split U h u, map_add, map_add, map_add]
  refine (walkUnitHolder_add_le U y β _ _).trans (add_le_add ?_ hRemainder)
  unfold walkUnitCommutatorDivergence
  simp only [map_sum, map_add]
  refine (walkUnitHolder_sum_le U y β _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin 4, (A + A) := Finset.sum_le_sum fun i _ =>
      (walkUnitHolder_add_le U y β _ _).trans (add_le_add (hBack i) (hFront i))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring

set_option maxHeartbeats 4000000 in
-- All nine sources run through the same physical scalar Green operator.
/-- The transposed commutator factor estimate in clause (ii). -/
theorem retained_walk_unit_Ep_holder_local [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Cfg} {c_sf δ Ch β β₀ ε B₀ Bβ Bε₀ Bεβ : ℝ}
    (hδ : 0 ≤ δ) (hCh : 1 ≤ Ch) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hβ₀ : β ≤ β₀)
    (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hBεβ : 0 ≤ Bεβ)
    (hTransport : RetainedWalkCubeTransport U V q.1 (cubeC hM hR (q := q)) c_sf)
    (hLeibniz : RetainedWalkCubeLeibniz U q.1 (cubeC hM hR (q := q)))
    (hDiff : RetainedWalkCubeFirstDifferences U ΩD q.1 (cubeC hM hR (q := q)))
    (hUc : ∀ i z, U i z ∈ G.complexified)
    (y p : Bp S) (hy : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hp : p.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hNear : RetainedWalkCubeNeighbourhood q.1 (cubeC hM hR (q := q)) δ Ch y p)
    (hNearP : RetainedWalkCubeNeighbourhood q.1 (cubeC hM hR (q := q)) δ Ch p p)
    (hWc : ∀ w : Bp S, ∀ z ∈ block[w], Wf S U w.1 z ∈ G.complexified)
    (hWnorm : ∀ z ∈ block[p], ∀ A : Mat,
      ‖Ad (Wf S U p.1 z) A‖ ≤ 2 * ‖A‖ ∧ ‖Ad (Wf S U p.1 z)⁻¹ A‖ ≤ 2 * ‖A‖)
    (h : Fine → ℝ) (hProducts : RetainedWalkCubeProducts U V q.1 h Ch y p)
    (hFirst : ∀ b i z, ‖walkCubeCutoffDifference b i h z‖ ≤ Ch / sM S q.1)
    (hVar : ∀ x ∈ block[p], ∀ z ∈ block[p],
      |h x - h z| ≤ (Ch / sM S q.1) * (a0 S * aB S p))
    (hSecond : ∀ i z, S.ef (z - unit _ i) ∈ ΩD →
      ‖WalkCommutators.dbw (aC S) i (walkCubeCutoffDifference false i h) z‖ ≤ Ch / (sM S q.1)^2)
    (ζ : Fine → ℝ) (hζ : ∀ z ∉ walkCubeEnlargedBlock y, ζ z = 0)
    (u : J) (huLie : ∀ z, u z ∈ G.lieC) (huBlock : ∀ z, z ∉ block[p] → u z = 0)
    (huDom : ∀ z ∉ S.ef ⁻¹' ΩD, u z = 0) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    (∀ κ z, z ∈ nearD T D → U κ z = W κ z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    ScalarPhysicalPropagatorClaims (S := T) hG Ω V W δ β₀ ε B₀ Bβ Bε₀ Bεβ →
    let K : Module.End ℂ J := Gp T hG (fun _ => True) logM U 1 D
    let Ep := hmulL h * K * WalksG.Kp (DeltaP S (fun _ => True) logM U 1) (hmulL h)
    let R := Real.exp (-(δ * dB S y p))
    let E := Real.exp (34 * (S.L : ℝ) * δ)
    let n := 3 * (8 * (S.L : ℝ) + 2)^4
    let Cn := 2^10 * (N : ℝ) * n * Ch^2 * (S.L : ℝ)^6 * E
    let Z := walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ + ‖ζ‖
    walkUnitHolder U y β (hmulL ζ (Ep u)) ≤ Cn * (B₀ + Bβ) / (S.L : ℝ)^S.mM * Z * (R * ‖u‖) := by
  intro T Ω D hUW hOps hBounds K Ep R E n Cn Z
  let a := a0 S * aB S y
  let ap := a0 S * aB S p
  let aj := sp S.L S.k q.1
  let M : ℝ := (S.L : ℝ)^S.mM
  let m := Ch / sM S q.1
  let d₂ := Ch / (sM S q.1)^2
  let A := ‖u‖
  let ζ₁ : Fine → ℝ := fun z => ζ z * h z
  have hζ₁ (z : Fine) (hz : z ∉ walkCubeEnlargedBlock y) : ζ₁ z = 0 := by
    simp only [ζ₁, hζ z hz, zero_mul]
  have hProd : walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ₁ + ‖ζ₁‖ ≤ (1 + Ch) * Z := by
    simpa only [ζ₁, Z, add_zero] using ((hProducts.2.2 β hβ hβ₁).1 ζ 0 hζ)
  have ha : 0 ≤ a := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hap : 0 < ap := mul_pos (a0_pos S) (aB_pos S p)
  have haj : 0 < aj := Lattices.sp_pos S.Lpos _
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hM₁ : 1 ≤ M := one_le_pow₀ hL
  have hMpos : 0 < M := zero_lt_one.trans_le hM₁
  have hsM : sM S q.1 = M * aj := by dsimp only [sM, M, aj]; push_cast; rfl
  have hsMpos := sM_pos (S := S) q.1
  have hm : 0 ≤ m := div_nonneg (zero_le_one.trans hCh) hsMpos.le
  have hd₂ : 0 ≤ d₂ := div_nonneg (zero_le_one.trans hCh) (sq_nonneg _)
  have hRnon : 0 ≤ R := (Real.exp_pos _).le
  have hA : 0 ≤ A := norm_nonneg _
  have hE : 1 ≤ E := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by positivity)
  have hn : 1 ≤ n := by
    dsimp only [n]
    have h := one_le_pow₀ (show 1 ≤ 8 * (S.L : ℝ) + 2 by linarith) (n := 4)
    linarith
  have hZ : 0 ≤ Z := add_nonneg holderNorm_nonneg (norm_nonneg _)
  have haScale : a ≤ S.L * aj := hNear.2.2.2.1
  have hpScale : aj / S.L ≤ ap := hNearP.2.2.1
  have hpClip (z : Fine) (hz : z ∈ block[p]) : z ∈ tcube S q.1 (cubeC hM hR (q := q)) 3 := by
    have h₁ := ((hNearP.1 p hp).2.2 p (retained_walk_unit_near_self p)).2 hz
    exact tcube_mono S q.1 _ (by decide : 1 ≤ 3) h₁
  have hum (z : Fine) (hz : z ∉ D) : u z = 0 := by
    by_cases hz' : z ∈ block[p]
    · exact huDom z (fun h => hz ((hGeo.clipped z (hpClip z hz')).mpr h))
    · exact huBlock z hz'
  have hma : m * a ≤ Ch * S.L / M := by
    calc
      _ ≤ m * (S.L * aj) := mul_le_mul_of_nonneg_left haScale hm
      _ = _ := by dsimp only [m]; rw [hsM]; field_simp [haj.ne', hMpos.ne']
  let P := 6 * (1 + Ch) * Ch * (S.L : ℝ) * Bβ / M * Z * (R * A)
  have hSource (b : Bool) (i : Fin 4) :
      let f : J := fun z => walkCubeCutoffDifference b i h (if b then z - unit _ i else z) • u z
      walkUnitHolder U y β (hmulL ζ₁ (K (signedDiff (T := S) b (aC S) U i f))) ≤ P := by
    intro f
    have hfSupp (z : Fine) (hz : z ∉ walkCubeEnlargedBlock p) : f z = 0 := by
      have huz : u z = 0 := huBlock z fun hz' => hz (show Blocks.dinf z p.1 < S.L ^ S.toDomSeq.sc p.1 by
        have hd := dinf_le_half S hz'
        have hHalf := Blocks.two_half_add_one S.L_odd (S.toDomSeq.sc p.1)
        omega)
      dsimp only [f]
      rw [huz, smul_zero]
    have hfDom (z : Fine) (hz : z ∉ D) : f z = 0 := by
      dsimp only [f]
      rw [hum z hz, smul_zero]
    have hfLie (z : Fine) : f z ∈ G.lieC := (G.lieCSubmodule hG).smul_mem _ (huLie z)
    have hfVal (z : Fine) : ‖f z‖ ≤ m * A := by
      dsimp only [f]
      rw [norm_smul]
      exact mul_le_mul (hFirst _ _ _) ((norm_le_pi_norm u z) : ‖u z‖ ≤ A) (norm_nonneg _) hm
    have h' := (retained_walk_unit_FD_holder_principal hG hM hR hme heM hq hGeo hδ hβ hβ₁ hβ₀
      hBβ hBεβ hTransport y p hy hp ζ₁ hζ₁ f (mul_nonneg hm hA) hfLie hfSupp hfVal
      b b i i hfDom hUW hOps hBounds).1
    have hProd' : ‖ζ₁‖ + walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ₁ ≤ (1 + Ch) * Z := by
      rw [add_comm]
      exact hProd
    calc
      _ ≤ 6 * (Bβ * R) * (a * ((‖ζ₁‖ + walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ₁) * (m * A))) := h'
      _ ≤ 6 * (Bβ * R) * (a * (((1 + Ch) * Z) * (m * A))) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hProd' (by positivity)) ha) (by positivity)
      _ = (m * a) * (6 * (1 + Ch) * Bβ * Z * (R * A)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hma (by positivity)).trans_eq (by dsimp only [P]; ring)
  let r := walkUnitCommutatorRemainder U h u
  have hrLie := retained_walk_unit_commutator_remainder_lie hG U hWc hUc h u huLie
  have hu' (z : Fine) : ‖u z‖ ≤ A := norm_le_pi_norm u z
  have h₂ (i : Fin 4) (z : Fine) (hz : u (z - unit _ i) ≠ 0) :
      ‖WalkCommutators.dbw (aC S) i (walkCubeCutoffDifference false i h) z‖ ≤ d₂ :=
    hSecond i z (not_not.mp (fun hz' => hz (huDom _ hz')))
  obtain ⟨hrSupp, hrVal⟩ := retained_walk_unit_commutator_remainder_bound
    p hp hNearP hLeibniz h u hm hd₂ hA hu' huBlock hWnorm hVar h₂
  let A' := 24 * Ch * (S.L : ℝ) / (M * aj^2) * A
  have hA' : 0 ≤ A' := by dsimp only [A']; positivity
  have hrVal' (z : Fine) : ‖r z‖ ≤ A' := by
    have hLin : ap⁻¹ ≤ S.L / aj := by
      have hPos := div_pos haj (by linarith : (0 : ℝ) < S.L)
      simpa only [one_div, inv_div] using one_div_le_one_div_of_le hPos hpScale
    have hOne : 4 * m / ap ≤ 4 * Ch * S.L / (M * aj^2) := by
      rw [div_eq_mul_inv]
      refine (mul_le_mul_of_nonneg_left hLin (by positivity : 0 ≤ 4 * m)).trans_eq ?_
      dsimp only [m]; rw [hsM]; field_simp [hMpos.ne', haj.ne']
    have hTwo : 8 * d₂ ≤ 8 * Ch * S.L / (M * aj^2) := by
      have hi : M⁻¹ ≤ S.L := (inv_le_one_of_one_le₀ hM₁).trans hL
      have h' := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 8 * Ch / (M * aj^2))
      calc
        _ = (8 * Ch / (M * aj^2)) * M⁻¹ := by dsimp only [d₂]; rw [hsM]; field_simp [hMpos.ne', haj.ne']
        _ ≤ (8 * Ch / (M * aj^2)) * S.L := h'
        _ = _ := by ring
    have hSum := add_le_add hOne hTwo
    have hRest : 0 ≤ Ch * S.L / (M * aj^2) := by positivity
    have hAll : 4 * m / ap + 8 * d₂ ≤ 24 * Ch * S.L / (M * aj^2) := by
      refine hSum.trans ?_
      calc
        _ = 12 * (Ch * S.L / (M * aj^2)) := by ring
        _ ≤ 24 * (Ch * S.L / (M * aj^2)) :=
          mul_le_mul_of_nonneg_right (by norm_num) hRest
        _ = _ := by ring
    exact (hrVal z).trans (mul_le_mul_of_nonneg_right hAll hA)
  let w := K r
  have hwDom (z : Fine) (hz : z ∉ S.ef ⁻¹' ΩD) : w z = 0 := by
    let zT : Site (SequenceAverages.N0 T) := z
    have hzD : zT ∉ D := fun hz' => hz hz'.1
    have hFixed : piF0 hG D w = w := (Gp_supp T hG U 1 D (fun _ => True) logM r).1
    let P₀ : Site (SequenceAverages.N0 T) → Mat := fun s => piProj hG (w s)
    have hVal : D.indicator P₀ zT = w z := congrFun hFixed zT
    exact hVal.symm.trans (Set.indicator_of_notMem hzD P₀)
  have hLocal := retained_walk_unit_green_near_sum hG hM hR hme heM hq hGeo hδ hB₀ y p hy hp hNear
    r hA' hrLie hrSupp hrVal' hUW hOps hBounds
  let t := 24 * n * Ch * (S.L : ℝ)^5 * E * B₀ / M * (R * A)
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hTerm : n * B₀ * ((S.L : ℝ) * a)^2 * (E * R) * A' ≤ t := by
    have hScale := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg S.L) ha)
      (mul_le_mul_of_nonneg_left haScale (Nat.cast_nonneg _)) 2
    calc
      _ ≤ n * B₀ * ((S.L : ℝ) * (S.L * aj))^2 * (E * R) * A' :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hScale
          (by positivity)) (by positivity)) hA'
      _ = _ := by dsimp only [t, A']; field_simp [haj.ne', hMpos.ne']
  have hwVal (z : Fine) (hz : Blocks.dinf z y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1) : ‖w z‖ ≤ t :=
    (hLocal z (hz.trans (by omega))).1.trans hTerm
  have hwD (_ : 1 ≤ S.toDomSeq.sc y.1) (b' : Bool) (i' : Fin 4) (z : Fine)
      (hz : Blocks.dinf z y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1) :
      a * ‖signedDiff (T := S) b' (aC S) U i' w z‖ ≤ t := by
    have h' := (hLocal z (hz.trans (by omega))).2 b' i'
    have hL₂ : (S.L : ℝ) ≤ (S.L : ℝ)^2 := by nlinarith only [hL, sq_nonneg ((S.L : ℝ) - 1)]
    have hScale := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL₂ ha) ha
    calc
      _ ≤ a * (n * B₀ * (S.L * a) * (E * R) * A') := mul_le_mul_of_nonneg_left h' ha
      _ = n * B₀ * (S.L * a * a) * (E * R) * A' := by ring
      _ ≤ n * B₀ * ((S.L : ℝ) * a)^2 * (E * R) * A' := by
        have h'' : S.L * a * a ≤ ((S.L : ℝ) * a)^2 := hScale.trans_eq (by ring)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h''
          (by positivity)) (by positivity)) hA'
      _ ≤ _ := hTerm
  let B := 192 * n * Ch^2 * (S.L : ℝ)^5 * E * B₀ / M * Z * (R * A)
  have hRest : walkUnitHolder U y β (hmulL ζ₁ w) ≤ B := by
    have h' := retained_walk_unit_holder_from_differences hDiff y hy hβ hβ₁ ζ₁ w ht hζ₁ hwDom hwVal hwD
    have hProd' := hProd.trans (mul_le_mul_of_nonneg_right (by linarith only [hCh] : 1 + Ch ≤ 2 * Ch) hZ)
    exact h'.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hProd'
      (by norm_num)) ht).trans_eq (by dsimp only [B, t]; ring))
  have hCoeff (v : J) : hmulL ζ (hmulL h v) = hmulL ζ₁ v := by
    funext z
    change (ζ z : ℂ) • ((h z : ℂ) • v z) = (ζ₁ z : ℂ) • v z
    rw [smul_smul]
    exact congrArg (fun s : ℂ => s • v z) (Complex.ofReal_mul _ _).symm
  have hTotal := retained_walk_unit_Ep_holder_of_source_bounds U y β K ζ h u (A := P) (B := B)
    (fun i => by rw [hCoeff]; exact hSource false i)
    (fun i => by rw [hCoeff]; exact hSource true i) (by rw [hCoeff]; exact hRest)
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hL₅ : 1 ≤ (S.L : ℝ)^5 := one_le_pow₀ hL
  have hLA : 1 ≤ (N : ℝ) * n * (S.L : ℝ)^5 * E := by
    have h := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN hn)
      (one_le_mul_of_one_le_of_one_le hL₅ hE)
    exact h.trans_eq (by ring)
  have hP : 48 * (1 + Ch) * Ch * S.L ≤ Cn := by
    have hCh' : 1 + Ch ≤ 2 * Ch := by linarith only [hCh]
    have hBase := mul_le_mul_of_nonneg_right hCh' (by positivity : 0 ≤ 48 * Ch * S.L)
    have hLower := mul_le_mul_of_nonneg_left hLA (by positivity : 0 ≤ 96 * Ch^2 * (S.L : ℝ))
    dsimp only [Cn]
    nlinarith only [hBase, hLower, mul_nonneg (Nat.cast_nonneg N)
      (show 0 ≤ n * Ch^2 * (S.L : ℝ)^6 * E by positivity)]
  have hB : 192 * n * Ch^2 * (S.L : ℝ)^5 * E ≤ Cn := by
    have hNL := one_le_mul_of_one_le_of_one_le hN hL
    have hLower := mul_le_mul_of_nonneg_right hNL (by positivity : 0 ≤ 192 * n * Ch^2 * (S.L : ℝ)^5 * E)
    dsimp only [Cn]
    nlinarith only [hLower, mul_nonneg (Nat.cast_nonneg N)
      (show 0 ≤ n * Ch^2 * (S.L : ℝ)^6 * E by positivity)]
  have hPB := add_le_add (mul_le_mul_of_nonneg_right hP hBβ) (mul_le_mul_of_nonneg_right hB hB₀)
  have hFinal := mul_le_mul_of_nonneg_right hPB
    (mul_nonneg (inv_nonneg.mpr hMpos.le) (mul_nonneg hZ (mul_nonneg hRnon hA)))
  apply hTotal.trans
  change 8 * P + B ≤ Cn * (B₀ + Bβ) / M * Z * (R * A)
  calc
    _ = (48 * (1 + Ch) * Ch * ↑S.L * Bβ + 192 * n * Ch^2 * ↑S.L^5 * E * B₀) *
      (M⁻¹ * (Z * (R * A))) := by dsimp only [P, B]; ring
    _ ≤ _ := hFinal
    _ = _ := by ring

end

end CoreLean.WalkLocal
