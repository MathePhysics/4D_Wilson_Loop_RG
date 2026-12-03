import CoreLean.WalkVectorDirichletEllipticRemainder

/-! The transposed elliptic commutator on a retained walk cube. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  SequenceOperators CompressedInverse WalkCommutators
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable (q : (WalkBridge.toScales S hM hR).Idx)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

private theorem elliptic_cutoff_support {x : Fine} (hx : hWDir S hM hR hD q x ≠ 0) :
    dist (S.ef x) (cubeC hM hR (q := q)) < 2 / 3 * sM S q.1 := by
  apply lt_of_not_ge fun h => hx (hWDir_support S hM hR hD q ?_)
  have heq : dT (WalkBridge.toScales S hM hR).hℓ (WalkBridge.lift S x)
      (cen ((WalkBridge.toScales S hM hR).s q.1) q.2) =
      dist (S.ef x) (cubeC (S := S) hM hR (q := q)) := by
    rw [dT_eq, dist_eq_norm]
    rfl
  rwa [heq]

omit [NeZero N] in
/-- The divergence part vanishes outside the inner cube, since the
cutoff and both of its one-step neighbors vanish there. -/
theorem vector_dirichlet_elliptic_divergence_zero_far
    (U : Config N (SequenceAverages.N0 S)) (J : Forms) (i : Fin 4) (x : Fine)
    (hx : sM S q.1 < dist (S.ef x) (cubeC hM hR (q := q))) :
    ∑ ν, divPart ((SequenceAverages.a0 S : ℝ) : ℂ) (sBw U ν) (sFw U ν)
      (fun z => (hWDir S hM hR hD q z : ℂ)) (J i) x = 0 := by
  let h := hWDir S hM hR hD q
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hη := eta_pos (k := S.k) S.Lpos
  have hSize : 3 * eta S.L S.k ≤ sM S q.1 := by
    have hM' : (12 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hM
    have hq' := one_le_pow₀ hL (n := (q.1 : ℕ))
    have hprod := mul_le_mul hM' hq' zero_le_one
      (by positivity : 0 ≤ (S.L : ℝ) ^ S.mM)
    have hstep := mul_le_mul_of_nonneg_right hprod hη.le
    have hscale : sM S q.1 = ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ)) * eta S.L S.k := by
      simp only [sM, sp, Nat.cast_pow]
      ring
    rw [hscale]
    linarith
  have hz (z : Fine) (hzx : Blocks.dinf x z ≤ 1) : h z = 0 := by
    by_contra hh
    have hsup := elliptic_cutoff_support hM hR hD q hh
    have hdist : dist (S.ef x) (S.ef z) ≤ eta S.L S.k := by
      rw [dist_eq_norm, norm_emb_sub S.Lpos (SequenceAverages.N0_eq S)]
      have hcast : (Blocks.dinf x z : ℝ) ≤ 1 := by exact_mod_cast hzx
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hcast hη.le
    have htri := dist_triangle (S.ef x) (S.ef z) (cubeC hM hR (q := q))
    linarith
  have h₀ : h x = 0 := hz _ (by rw [dinf_self'' S]; norm_num)
  refine Finset.sum_eq_zero fun ν _ => ?_
  have hp : h (x + unit _ ν) = 0 := hz _ (by rw [Blocks.dinf_comm]; exact dinf_add_unit x ν)
  have hm : h (x - unit _ ν) = 0 := hz _ (by
    have hh := dinf_add_unit (x - unit _ ν) ν
    rwa [sub_add_cancel] at hh)
  rw [congrFun (vector_laplacian_divpart_as_backward S U _ ν (fun z => (h z : ℂ)) (J i)) x]
  simp [Dbw, WalkCommutators.dfw, WalkCommutators.dF, sub_add_cancel, h₀, hp, hm, Ad]

set_option maxHeartbeats 5500000 in
/-- The order-zero part of the transposed elliptic commutator has
inverse-square spacing and support in a fixed weighted neighborhood
of the source block. The local inverse reads it only on retained bonds. -/
theorem vector_dirichlet_transposed_elliptic_remainder_profile
    {G : GaugeGroup N} (hG : G.LieInput)
    (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hM2 : 2 ≤ S.mM) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hFine : 1 < SequenceAverages.N0 S)
    (U : Config N (SequenceAverages.N0 S)) (J : Forms)
    {H K α C₁ C₂ : ℝ}
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hJ : ∀ i x, ‖J i x‖ ≤ H)
    (hU : ∀ j z Z, ‖Ad (U j z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U j z)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (h1 : 0 ≤ C₁) (hC₁ : ∀ x y, |prof x - prof y| ≤ C₁ * |x - y|) (h2 : 0 ≤ C₂)
    (hC₂ : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hα : 0 ≤ α) (hα' : α ≤ 1 / 512) (hω : 10 * α * (S.L : ℝ) ≤ 1 / 48)
    (X : Forms) (g : Fine → GLN) (hg : ∀ z, (g z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := scalarCubeDir hM hR hme heM hD q
    let F := vectorCubeGreen hM hR hme heM hD hG U q
    let h := hWDir S hM hR hD q
    let k₁ := 776 * max C₁ 3 * S.L + 3
    let k₂ := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * (S.L : ℝ) ^ 2
    let B := 4 * k₂ * (S.L : ℝ) ^ 2 +
      ((120 + 504 * ((N : ℝ) * Real.sqrt N)) * (10 * α * S.L) + 768 * N * K ^ 2 * S.L) * k₁ * S.L
    (18 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)) →
    WideDom T D → RegFieldOn T D X α →
    (∀ μ z, z ∈ nearD T D → U μ z = (cfgX X).gauge g μ z) →
    (∀ (F : Form1 N (SequenceAverages.N0 T)) (q : ℕ × Site (SequenceAverages.N0 T) × Fin 4),
      q ∈ QB T → ‖Qat T U F q‖ ≤ K * (((T.L : ℝ) ^ q.1) ^ 4)⁻¹ *
        ∑ b ∈ Bq T q.1 q.2.1 q.2.2, ‖F b.2 b.1‖) →
    ∀ p : Bp T, (∀ i x, bc T.toDomSeq x ≠ p.1 → J i x = 0) →
      let a := SequenceAverages.a0 T
      let KJ : Forms := HL h (Asop S hG U J) - Asop S hG U (HL h J)
      let DJ : Forms := fun i x => ∑ ν, divPart (a : ℂ) (sBw U ν) (sFw U ν)
        (fun z => (h z : ℂ)) (J i) x
      let Rj : Forms := fun i => (bondsOf D i).indicator ((KJ - DJ) i)
      F Rj = F (KJ - DJ) ∧
        (∀ i x, (a * (T.L : ℝ) ^ T.toDomSeq.sc x) ^ 2 * ‖Rj i x‖ ≤
          (B / (S.L : ℝ) ^ S.mM) * H) ∧
        (∀ i x, 16 * (S.L : ℝ) + 4 < T.dF p.1 (bc T.toDomSeq x) → Rj i x = 0) := by
  classical
  dsimp only
  intro hRMT hwide hX hagree hQ p hJs
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let D := scalarCubeDir hM hR hme heM hD q
  let F := vectorCubeGreen hM hR hme heM hD hG U q
  let a := SequenceAverages.a0 T
  let L := (S.L : ℝ)
  let h := hWDir S hM hR hD q
  let k₁ := 776 * max C₁ 3 * L + 3
  let k₂ := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * L ^ 2
  let B := 4 * k₂ * L ^ 2 +
    ((120 + 504 * ((N : ℝ) * Real.sqrt N)) * (10 * α * L) + 768 * N * K ^ 2 * L) * k₁ * L
  let KJ : Forms := HL h (Asop S hG U J) - Asop S hG U (HL h J)
  let DJ : Forms := fun i x => ∑ ν, divPart (a : ℂ) (sBw U ν) (sFw U ν)
    (fun z => (h z : ℂ)) (J i) x
  let Rj : Forms := fun i => (bondsOf D i).indicator ((KJ - DJ) i)
  let R := 16 * L + 4
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hM₀ : 0 < L ^ S.mM := pow_pos hL₀ _
  have hk₁ : 0 ≤ k₁ := by
    have h₃ : (0 : ℝ) ≤ max C₁ 3 := le_max_of_le_right (by norm_num)
    dsimp only [k₁]; positivity
  have hk₂ : 0 ≤ k₂ := by dsimp only [k₂]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hRMT₂ : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by linarith
  have hnT : ∀ l, 4 * SequenceAverages.hS T + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS T) T.mT T.k l := hn
  have hCsub : D ⊆ S.ef ⁻¹' ΩD := by
    dsimp only [D, scalarCubeDir]
    rw [dite_eq_left hq]
    exact Set.inter_subset_left
  have hfar (i : Fin 4) (x : Fine) (hx : sM S q.1 < dist (S.ef x) (cubeC hM hR (q := q))) :
      (KJ - DJ) i x = 0 := by
    have hKf := K_far_of_support hM hR hqt hG hML hRMS hn U h
      (fun z hz => elliptic_cutoff_support hM hR hD q hz) J i hx
    have hDf := vector_dirichlet_elliptic_divergence_zero_far hM hR hD q U J i x hx
    change KJ i x - DJ i x = 0
    rw [show KJ i x = 0 from hKf, show DJ i x = 0 from hDf, sub_zero]
  have hRj (i : Fin 4) (x : Fine) :
      (a * (T.L : ℝ) ^ T.toDomSeq.sc x) ^ 2 * ‖Rj i x‖ ≤ (B / L ^ S.mM) * H := by
    by_cases hb : x ∈ bondsOf D i
    · change _ * ‖(bondsOf D i).indicator ((KJ - DJ) i) x‖ ≤ _
      rw [Set.indicator_of_mem hb]
      by_cases hx : dist (S.ef x) (cubeC hM hR (q := q)) ≤ sM S q.1
      · exact vector_dirichlet_elliptic_remainder_near hG hM hR hme heM hD q hq
          hM2 hRMS hn hFine U J i x hx (hCsub hb.1) hb.1 hb.2 hH hK hJ hU
          h1 hC₁ h2 hC₂ hα hα' hω X g hg hRMT₂ hwide hX hagree hQ
      · rw [hfar i x (lt_of_not_ge hx), norm_zero, mul_zero]
        positivity
    · change _ * ‖(bondsOf D i).indicator ((KJ - DJ) i) x‖ ≤ _
      rw [Set.indicator_of_notMem hb, norm_zero, mul_zero]
      positivity
  have hRjs (i : Fin 4) (x : Fine) (hx' : R < T.dF p.1 (bc T.toDomSeq x)) :
      Rj i x = 0 := by
    have hdist : 16 * L + 2 < T.dF x p.1 := by
      have htri := T.dF_triangle p.1 x (bc T.toDomSeq x)
      have hbc := dF_bc_le (S := T) x
      rw [T.dF_comm p.1 x] at htri
      dsimp only [R] at hx'
      linarith
    change (bondsOf D i).indicator ((KJ - DJ) i) x = 0
    by_cases hx₀ : dist (S.ef x) (cubeC hM hR (q := q)) ≤ sM S q.1
    · by_cases hxm : x ∈ bondsOf D i
      · rw [Set.indicator_of_mem hxm]
        change (HL h (Asop S hG U J) - Asop S hG U (HL h J)) i x - DJ i x = 0
        rw [K_near_eq_for_cutoff hM hR hqt hme heM hG hM2 hRMS hRMT₂ hn U h J i hx₀]
        exact vector_elliptic_remainder_zero_far_source T hG U h J i x hnT hRMT p hJs hdist
      · exact Set.indicator_of_notMem hxm _
    · simp only [hfar i x (lt_of_not_ge hx₀), Set.indicator_apply, ite_self]
  have hcut : F Rj = F (KJ - DJ) := by
    have hp : piF1 hG D Rj = piF1 hG D (KJ - DJ) := by
      funext i x
      change (bondsOf D i).indicator (fun t => piProj hG (Rj i t)) x =
        (bondsOf D i).indicator (fun t => piProj hG ((KJ - DJ) i t)) x
      by_cases hx : x ∈ bondsOf D i
      · simp only [Set.indicator_of_mem hx, Rj]
      · simp only [Set.indicator_of_notMem hx]
    have hP (f : Forms) : F (piF1 hG D f) = F f := cinv_P (piF1_idem hG D) f
    rw [← hP Rj, hp, hP]
  exact ⟨hcut, hRj, hRjs⟩


set_option maxHeartbeats 5500000 in
-- The compression reads the remainder on retained bonds only.
/-- The complete transposed elliptic contribution from one local
determining block. Both the divergence and the order-zero remainder
have an inverse-large-block factor and exponential decay. -/
theorem vector_dirichlet_transposed_elliptic_single
    {G : GaugeGroup N} (hG : G.LieInput)
    (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hM2 : 2 ≤ S.mM) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hFine : 1 < SequenceAverages.N0 S)
    (U : Config N (SequenceAverages.N0 S)) (J : Forms)
    {Bv Bg ρ C H K α C₁ C₂ : ℝ}
    (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hJ : ∀ i x, ‖J i x‖ ≤ H)
    (hU : ∀ j z Z, ‖Ad (U j z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U j z)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (h1 : 0 ≤ C₁) (hC₁ : ∀ x y, |prof x - prof y| ≤ C₁ * |x - y|) (h2 : 0 ≤ C₂)
    (hC₂ : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hα : 0 ≤ α) (hα' : α ≤ 1 / 512) (hω : 10 * α * (S.L : ℝ) ≤ 1 / 48)
    (X : Forms) (g : Fine → GLN) (hg : ∀ z, (g z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := scalarCubeDir hM hR hme heM hD q
    let F := vectorCubeGreen hM hR hme heM hD hG U q
    let h := hWDir S hM hR hD q
    let r := ρ - 2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    let k₁ := 776 * max C₁ 3 * S.L + 3
    let k₂ := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * (S.L : ℝ) ^ 2
    let V := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
    let B := 4 * k₂ * (S.L : ℝ) ^ 2 +
      ((120 + 504 * ((N : ℝ) * Real.sqrt N)) * (10 * α * S.L) + 768 * N * K ^ 2 * S.L) * k₁ * S.L
    (18 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)) →
    0 ≤ r → ρ ≤ 7 / 8 * dsf1 T N → ClippedVectorKernel T U F Bv Bg →
    WideDom T D → RegFieldOn T D X α →
    (∀ μ z, z ∈ nearD T D → U μ z = (cfgX X).gauge g μ z) →
    (∀ (F : Form1 N (SequenceAverages.N0 T)) (q : ℕ × Site (SequenceAverages.N0 T) × Fin 4),
      q ∈ QB T → ‖Qat T U F q‖ ≤ K * (((T.L : ℝ) ^ q.1) ^ 4)⁻¹ *
        ∑ b ∈ Bq T q.1 q.2.1 q.2.2, ‖F b.2 b.1‖) →
    ∀ p : Bp T, (∑ y : Bp T, Real.exp (-(r * T.dF p.1 y.1)) ≤ C) →
      (∀ i x, bc T.toDomSeq x ≠ p.1 → J i x = 0) →
      ∀ k z, ‖HL h (F (HL h (Asop S hG U J) - Asop S hG U (HL h J))) k z‖ ≤
        ((12 * k₁ * S.L * Real.exp (2 * ρ * (8 * S.L + 2)) +
          (S.L : ℝ) ^ 2 * B * Real.exp (2 * r * (16 * S.L + 4))) / (S.L : ℝ) ^ S.mM) *
          V * C * H * Real.exp (-(r * T.dF z p.1)) := by
  classical
  dsimp only
  intro hRMT hr hρ' hKernel hwide hX hagree hQ p hsum hJs k z
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let D := scalarCubeDir hM hR hme heM hD q
  let F := vectorCubeGreen hM hR hme heM hD hG U q
  let a := SequenceAverages.a0 T
  let L := (S.L : ℝ)
  let h := hWDir S hM hR hD q
  let r := ρ - 2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ))
  let k₁ := 776 * max C₁ 3 * L + 3
  let k₂ := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * L ^ 2
  let V := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
  let B := 4 * k₂ * L ^ 2 +
    ((120 + 504 * ((N : ℝ) * Real.sqrt N)) * (10 * α * L) + 768 * N * K ^ 2 * L) * k₁ * L
  let KJ : Forms := HL h (Asop S hG U J) - Asop S hG U (HL h J)
  let DJ : Forms := fun i x => ∑ ν, divPart (a : ℂ) (sBw U ν) (sFw U ν)
    (fun z => (h z : ℂ)) (J i) x
  let Rj : Forms := fun i => (bondsOf D i).indicator ((KJ - DJ) i)
  let R := 16 * L + 4
  let s := Finset.univ.filter (fun y : Bp T => T.dF p.1 y.1 ≤ R)
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hM₀ : 0 < L ^ S.mM := pow_pos hL₀ _
  have hk₁ : 0 ≤ k₁ := by
    have h₃ : (0 : ℝ) ≤ max C₁ 3 := le_max_of_le_right (by norm_num)
    dsimp only [k₁]; positivity
  have hk₂ : 0 ≤ k₂ := by dsimp only [k₂]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hε : 0 ≤ Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg hL) (by positivity)
  have hrρ : r ≤ ρ := by dsimp only [r]; linarith
  have hRMT₂ : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by linarith
  obtain ⟨hcut, hRj, hRjFar⟩ := vector_dirichlet_transposed_elliptic_remainder_profile
    hM hR hme heM hD q hG hq hM2 hML hRMS hn hFine U J hH hK hJ hU h1 hC₁ h2 hC₂
    hα hα' hω X g hg hRMT hwide hX hagree hQ p hJs
  have hRjs (i : Fin 4) (x : Fine) (hx : (⟨bc T.toDomSeq x, bc_mem_detB T x⟩ : Bp T) ∉ s) :
      Rj i x = 0 :=
    hRjFar i x (lt_of_not_ge (by simpa [s] using hx))
  have hsumρ : ∑ y : Bp T, Real.exp (-(ρ * T.dF p.1 y.1)) ≤ C := by
    refine (Finset.sum_le_sum fun y _ => Real.exp_le_exp.mpr ?_).trans hsum
    exact neg_le_neg (mul_le_mul_of_nonneg_right hrρ (T.dF_nonneg _ _))
  have hDbd := vector_dirichlet_transposed_elliptic_divergence hG hM hR hme heM hD q hq
    U J hBv hρ hC hH hJ (fun i x Z => (hU i x Z).1) h1 hC₁ hRMT₂ hρ' hKernel p hsumρ hJs k z
  have hRbd := clipped_vector_scaled_source_blocks T U F hBv hBg hρ hρ' hKernel s Rj
    (fun _ => B / L ^ S.mM * H) (fun _ _ => by positivity) hRj hRjs k z
  have hsumS : ∑ y ∈ s, Real.exp (-(r * T.dF z y.1)) ≤
      Real.exp (2 * r * R) * C * Real.exp (-(r * T.dF z p.1)) := by
    let E := Real.exp (2 * r * R) * Real.exp (-(r * T.dF z p.1))
    calc
      _ ≤ ∑ y ∈ s, E * Real.exp (-(r * T.dF p.1 y.1)) := by
        refine Finset.sum_le_sum fun y hy => ?_
        have hy' : T.dF p.1 y.1 ≤ R := (Finset.mem_filter.mp hy).2
        have htri := T.dF_triangle z y.1 p.1
        rw [T.dF_comm y.1 p.1] at htri
        dsimp only [E]
        rw [← Real.exp_add, ← Real.exp_add]
        have ht := mul_le_mul_of_nonneg_left htri hr
        have hw := mul_le_mul_of_nonneg_left hy' hr
        exact Real.exp_le_exp.mpr (by linarith only [ht, hw])
      _ ≤ ∑ y : Bp T, E * Real.exp (-(r * T.dF p.1 y.1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ E)).trans_eq (by dsimp only [E]; ring)
  have hRb : ‖F Rj k z‖ ≤
      V * L ^ 2 * (B / L ^ S.mM * H) * (Real.exp (2 * r * R) * C * Real.exp (-(r * T.dF z p.1))) := by
    refine hRbd.trans ?_
    change V * L ^ 2 * (∑ y ∈ s, Real.exp (-(r * T.dF z y.1)) * (B / L ^ S.mM * H)) ≤ _
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsumS (by positivity))
      (by positivity)).trans_eq (by ring)
  have hDs : ‖HL h (F DJ) k z‖ ≤
      (12 * k₁ * L / L ^ S.mM) * V * H *
        (Real.exp (2 * ρ * (8 * L + 2)) * C * Real.exp (-(r * T.dF z p.1))) := by
    refine hDbd.trans ?_
    have he : Real.exp (-(ρ * T.dF z p.1)) ≤ Real.exp (-(r * T.dF z p.1)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hrρ (T.dF_nonneg _ _)))
    gcongr
  have hmem : h z ∈ Set.Icc (0 : ℝ) 1 :=
    (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S z)
  have hcutNorm : ‖HL h (F Rj) k z‖ ≤ ‖F Rj k z‖ := by
    change ‖(h z : ℂ) • F Rj k z‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hmem.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hmem.2
  change ‖HL h (F KJ) k z‖ ≤ _
  have hsumF : F KJ = F DJ + F Rj := by
    rw [hcut, F.map_sub KJ DJ]
    abel
  rw [hsumF, map_add, Pi.add_apply, Pi.add_apply]
  refine ((norm_add_le _ _).trans
    (add_le_add hDs (hcutNorm.trans hRb))).trans_eq ?_
  change _ = ((12 * k₁ * L * Real.exp (2 * ρ * (8 * L + 2)) + L ^ 2 * B * Real.exp (2 * r * R)) /
    L ^ S.mM) * V * C * H * Real.exp (-(r * T.dF z p.1))
  ring

end WalkLocal
end CoreLean
