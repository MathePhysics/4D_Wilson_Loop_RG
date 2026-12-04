import CoreLean.WalkCubeOps
import CoreLean.PropagatorsCorGaugeTrivialAssembly
import CoreLean.RetainedFluctuationPropagatorRegionalPlaquettes

/-! The local sequence of a walk cube at a small field. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SFBounds SFBox WalkBridge SmallFieldBlocks SequenceAverages
  SequenceOperators PairConcrete CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "admissible" => fun _ : Matˣ => True

/-- The five physical operators and two compressed precisions that
depend on the retained bonds of the cube. -/
structure CubeSmallFieldOperatorAgreement {G : GaugeGroup N} (hG : G.LieInput)
    (D : Set Fine) (U V : Config N (SequenceAverages.N0 S)) : Prop where
  scalar :
    Gp S hG admissible logM U 1 D = Gp S hG admissible logM V 1 D
  block :
    blockInvD S hG admissible logM U 1 D = blockInvD S hG admissible logM V 1 D
  projection :
    PsD S hG admissible logM U 1 D = PsD S hG admissible logM V 1 D
  remainder :
    RsD S hG admissible logM U 1 D = RsD S hG admissible logM V 1 D
  vector :
    GsD S hG admissible logM U 1 D (aC_ne S) = GsD S hG admissible logM V 1 D (aC_ne S)
  scalarPrecision :
    piF0 hG D * DeltaP S admissible logM U 1 = piF0 hG D * DeltaP S admissible logM V 1
  vectorPrecision :
    piF1 hG D * DeltaAD S hG admissible logM U 1 D (aC_ne S) * piF1 hG D =
      piF1 hG D * DeltaAD S hG admissible logM V 1 D (aC_ne S) * piF1 hG D

/-- The clipped domain of the local sequence, including when the
original cube meets the Dirichlet boundary. -/
def cubeSmallFieldDomain (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' r : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (WalkBridge.toScales S hM hR).Idx} (hq : (WalkBridge.toDomains S hM hR).InD q)
    (ΩD : Set (Tor (ellT S.L S.mT))) : Set (Tor (ellT S.L S.mT)) :=
  ΩD ∩ {z | dist z (cubeC hM hR (q := q)) ≤ (cubeLoc hM hR hme heM (r := r) hq).ρ 0}

/-- The local small-field lemma at the physical cube, with the
gauge-trivial propagator coefficients chosen before the cube and field. -/
def RetainedCubeSmallFieldTheorem {G : GaugeGroup N} (hG : G.LieInput) (L : ℕ) : Prop :=
  ∃ m_sf : ℕ, 2 ≤ m_sf ∧
    ∃ a_sf δ₀ B₀ : ℝ, 0 < a_sf ∧ 0 < δ₀ ∧ 0 ≤ B₀ ∧
    ∀ β ε : ℝ, 0 ≤ β → β < 1 → 0 < ε → ε ≤ 1 →
    ∃ Bβ B'₀ B'β : ℝ, 0 ≤ Bβ ∧ 0 ≤ B'₀ ∧ 0 ≤ B'β ∧
    ∀ S : SeqDom, S.L = L →
    ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
      {e r : ℕ} (hme : m_sf + 1 ≤ e) (heM : e + 1 ≤ S.mM),
      r ≤ 4 → 21 * S.L ≤ S.L ^ (e - m_sf) →
    ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q)
      (ΩD : Set (Tor (ellT S.L S.mT))), S.IsWide ΩD →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ →
      α + α₁ ≤ min (1 / (32 * (S.L : ℝ))) (a_sf / (18 * (S.L : ℝ) ^ 2)) →
      let Q := tcube S q.1 (cubeC hM hR (q := q)) (r + 5)
      SmallOn G S q.1 Q U α α₁ →
      let T := (cubeLoc hM hR hme heM (r := r) hq).toSeqDom
      let Ω := cubeSmallFieldDomain hM hR hme heM (r := r) hq ΩD
      let D := T.ef ⁻¹' Ω
      (T.mM = m_sf ∧ T.R * T.L ^ T.mM = S.L ^ e ∧ T.IsWide Ω ∧
        ∀ x ∈ dirichletRegularSites T Ω, ∀ z, Blocks.dinf z x ≤ 1 → z ∈ Q) ∧
      ∃ (B : Form1 N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → Matˣ),
        (∀ x, u x ∈ G.carrier) ∧ (∀ i x, B i x ∈ G.lieC) ∧
        (∀ i x, x ∈ Q → x + unit _ i ∈ Q → U i x = (cfgX B).gauge u i x ∧
          (S.L : ℝ) ^ (q.1 : ℕ) * ‖B i x‖ ≤ 9 * (α + α₁)) ∧
        (∀ i j x, x ∈ Q → x + unit _ i ∈ Q → x + unit _ j ∈ Q →
          x + unit _ j + unit _ i ∈ Q →
          ((S.L : ℝ) ^ (q.1 : ℕ)) ^ 2 * ‖B i (x + unit _ j) - B i x‖ ≤ 18 * (α + α₁)) ∧
        let U₀ : Config N (SequenceAverages.N0 T) := RelativeAverage.oneC.gauge u
        let A := AdF1 u B
        let V := AverageHolo.moveC U₀ (truncD T D A)
        RetainedPropagatorConclusion (S := T) hG Ω U₀ A δ₀ β ε B₀ Bβ B'₀ B'β ∧
        CubeSmallFieldOperatorAgreement (S := T) hG D U V ∧
        ∀ U' : Config N (SequenceAverages.N0 T),
          (∀ i x, x ∈ Q → x + unit _ i ∈ Q → U i x = U' i x) →
          CubeSmallFieldOperatorAgreement (S := T) hG D U U'

section Geometry

variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' r : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {q : (WalkBridge.toScales S hM hR).Idx}
variable (hq : (WalkBridge.toDomains S hM hR).InD q)

omit [NeZero N] in
/-- For every allowed enlargement, the first positive local domain is
inside the first positive domain of the original sequence. -/
theorem cube_first_layer_subset_at (he : 2 ≤ e) (hr : r ≤ 4) :
    (cubeLoc hM hR hme heM (r := r) hq).toSeqDom.Ω 1 ⊆ S.Ω 1 := by
  let D := cubeLoc hM hR hme heM (r := r) hq
  intro z hz
  have hz₀ : z ∈ D.Ωl 1 := hz
  have hT := D.Ωl_subset_tgt one_ne_zero hz₀
  have hj : D.j = (q.1 : ℕ) := rfl
  by_cases hj₀ : D.j = 0
  · have heq : D.j + 1 = 1 := by omega
    rw [← heq, D.tgt_succ, heq] at hT
    exact hT.2
  by_cases hj₁ : D.j = 1
  · have h := D.tgt_eq
    rw [hj₁] at h
    rw [h] at hT
    exact hT.2
  have hj₂ : 2 ≤ (q.1 : ℕ) := by omega
  have hd := rho_zero_ge hM hR hme heM hq he hz₀
  have hρ := rho_zero_add_le hM hR hme heM (r := r) hq
  have hη := eta_pos (k := S.k) S.Lpos
  have hp := sM_pos (S := S) q.1
  have hr' : (r : ℝ) ≤ 4 := by exact_mod_cast hr
  have hc : dist z (cubeC (S := S) hM hR (q := q)) ≤ 10 * sM S q.1 := by
    push_cast at hρ
    have hLp : 0 ≤ (S.L : ℝ) * eta S.L S.k := by positivity
    nlinarith only [hd, hρ, hη, hp, hLp, mul_le_mul_of_nonneg_right hr' hp.le]
  exact S.Ω_anti (show 1 ≤ (q.1 : ℕ) - 1 by omega)
    (near_mem_prev hR (isWalkCube_of_InD hM hR hq) (by omega) hc)

omit [NeZero N] in
/-- The intersection of the cube domain with the original retained
domain is wide for the local sequence. -/
theorem cube_small_field_clipped_wide (he : 2 ≤ e) (hr : r ≤ 4)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hWide : WideDom S (S.ef ⁻¹' ΩD)) :
    let T := (cubeLoc hM hR hme heM (r := r) hq).toSeqDom
    WideDom T (T.ef ⁻¹' cubeSmallFieldDomain (S := S) hM hR hme heM (r := r) hq ΩD) := by
  intro T x y hy hxy
  have hw := cubeDir_wide hM hR hme heM (r := r) hq he x y hy hxy
  exact ⟨hWide x y (cube_first_layer_subset_at hM hR hme heM hq he hr hy) hxy, hw⟩

omit [NeZero N] in
/-- The clipped domain also satisfies the manuscript's continuous
wide-domain condition. -/
theorem cube_small_field_clipped_isWide (he : 2 ≤ e) (hr : r ≤ 4)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hWide : S.IsWide ΩD) :
    let T := (cubeLoc hM hR hme heM (r := r) hq).toSeqDom
    T.IsWide (cubeSmallFieldDomain (S := S) hM hR hme heM (r := r) hq ΩD) := by
  intro T
  refine Or.inr fun z ⟨y, hy, hzy⟩ => ⟨?_, ?_⟩
  · rcases hWide with h | h
    · rw [h]
      exact Set.mem_univ _
    · exact h z ⟨y, cube_first_layer_subset_at hM hR hme heM hq he hr hy, hzy⟩
  · have h := rho_zero_ge hM hR hme heM (r := r) hq he hy
    have ht := dist_triangle z y (cubeC (S := S) hM hR (q := q))
    change dist z y ≤ 5 * sp S.L S.k 1 at hzy
    rw [SeqDom.sp_succ, sp, pow_zero, one_mul] at hzy
    change dist z (cubeC (S := S) hM hR (q := q)) ≤ (cubeLoc hM hR hme heM (r := r) hq).ρ 0
    linarith only [h, ht, hzy]

omit [NeZero N] in
include hme heM in
private theorem cube_small_field_regular_room (hSep : 21 * S.L ≤ S.L ^ (e - m')) :
    (S.L : ℝ)^e + 20 * (S.L : ℝ)^m' * S.L + 5 ≤ (S.L : ℝ)^S.mM := by
  have hProd : S.L ^ (e - m') * S.L ^ m' = S.L ^ e := by
    rw [← pow_add]
    congr 1
    omega
  have hM₁ : 1 ≤ S.L ^ m' := Nat.one_le_pow _ _ S.Lpos
  have hE : 21 * S.L * S.L ^ m' ≤ S.L ^ e := by
    rw [← hProd]
    exact Nat.mul_le_mul_right _ hSep
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hE' : (21 : ℝ) * S.L * (S.L : ℝ)^m' ≤ (S.L : ℝ)^e := by exact_mod_cast hE
  have hF : (5 : ℝ) ≤ (S.L : ℝ)^e := by
    have hm : (1 : ℝ) ≤ (S.L : ℝ)^m' := by exact_mod_cast hM₁
    have h := mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ 21 * S.L by positivity)
    nlinarith only [h, hE', hL3]
  have hStep : (S.L : ℝ) * (S.L : ℝ)^e ≤ (S.L : ℝ)^S.mM := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by linarith) heM
  have h₀ : 0 ≤ (S.L : ℝ)^m' := by positivity
  have h₁ : 0 ≤ (S.L : ℝ)^e := by positivity
  nlinarith only [hE', hF, hStep, mul_nonneg (show (0 : ℝ) ≤ S.L by positivity) h₀,
    mul_nonneg (show (0 : ℝ) ≤ (S.L : ℝ) - 3 by linarith) h₁]

omit [NeZero N] in
set_option maxHeartbeats 2600000 in
-- The maximal local spacing suffices uniformly in all three layer positions.
/-- The regularity region of the clipped local sequence and the
neighbours of its sites lie in the given enlarged cube. -/
theorem cube_small_field_regular_sites (hSep : 21 * S.L ≤ S.L ^ (e - m'))
    (ΩD : Set (Tor (ellT S.L S.mT))) :
    let T := (cubeLoc hM hR hme heM (r := r) hq).toSeqDom
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := r) hq ΩD
    ∀ x ∈ dirichletRegularSites T Ω, ∀ z, Blocks.dinf z x ≤ 1 →
      z ∈ tcube S q.1 (cubeC hM hR (q := q)) (r + 5) := by
  intro T Ω x hx z hz
  change Site (SequenceAverages.N0 S) at x z
  let D := cubeLoc hM hR hme heM (r := r) hq
  let c := cubeC hM hR (q := q)
  let j : ℕ := q.1
  let η := eta S.L S.k
  let aj := sp S.L S.k j
  obtain ⟨i, _, y, hy, ⟨v, hv, hyv⟩, hxy⟩ := hx
  have hi : i ≤ j + 1 := layer_le hM hR hme heM (r := r) hq hy.1.1
  have hη : 0 < η := eta_pos S.Lpos
  have haj : 0 < aj := Lattices.sp_pos S.Lpos j
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hsp : sp S.L S.k i ≤ (S.L : ℝ) * aj := by
    change sp S.L S.k i ≤ (S.L : ℝ) * sp S.L S.k j
    rw [← SeqDom.sp_succ]
    unfold sp
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hi) hη.le
  have hηj : η ≤ aj := le_mul_of_one_le_left hη.le (one_le_pow₀ hL)
  have hz' : dist (S.ef z) (S.ef x) ≤ η := by
    rw [dist_eq_norm]
    change ‖Lattices.emb S.L S.k S.mT z - Lattices.emb S.L S.k S.mT x‖ ≤ η
    rw [norm_emb_sub S.Lpos (N0_eq S)]
    exact mul_le_of_le_one_left hη.le (by exact_mod_cast hz)
  have hyv' : dist y v ≤ 4 * η := by simpa only [sp, pow_zero, one_mul] using hyv
  have hv' : dist v c ≤ D.ρ 0 := hv.2
  have hxy' : dist (S.ef x) y ≤ 20 * (S.L : ℝ) ^ m' * ((S.L : ℝ) * aj) := by
    change dist (S.ef x) y ≤ 20 * (((S.L ^ m' : ℕ) : ℝ) * sp S.L S.k i) at hxy
    have h : dist (S.ef x) y ≤ 20 * (S.L : ℝ) ^ m' * sp S.L S.k i := by
      simpa only [Nat.cast_pow, mul_assoc] using hxy
    exact h.trans (mul_le_mul_of_nonneg_left hsp (by positivity))
  have hρ : D.ρ 0 ≤ (5 + r : ℝ) * sM S j + (S.L : ℝ) ^ e * aj := by
    change (5 + r : ℝ) * sM S j + 2 * ((S.L ^ e : ℕ) : ℝ) *
      (∑ i ∈ Finset.Ico 0 j, sp S.L S.k i) ≤ _
    push_cast
    have h := sum_sp_le S j
    change _ ≤ aj / 2 at h
    have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * (S.L : ℝ) ^ e)
    linarith only [h']
  have hroom := cube_small_field_regular_room (S := S) hme heM hSep
  have hM' : sM S j = (S.L : ℝ)^S.mM * aj := by simp only [sM, Nat.cast_pow, aj]
  have ht₁ := dist_triangle (S.ef z) (S.ef x) c
  have ht₂ := dist_triangle (S.ef x) y c
  have ht₃ := dist_triangle y v c
  change dist (S.ef z) c ≤ (((r + 5 : ℕ) : ℝ) + 1) * sM S j
  push_cast
  nlinarith only [ht₁, ht₂, ht₃, hz', hxy', hyv', hv', hρ, hηj,
    mul_le_mul_of_nonneg_right hroom haj.le, hM']

end Geometry

/-- The seven locality identities for arbitrary configurations agreeing
on the bonds used by the compressed operators. -/
theorem cube_small_field_operators_agree {G : GaugeGroup N} (hG : G.LieInput)
    (D : Set Fine) (U V : Config N (SequenceAverages.N0 S))
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hWide : WideDom S D)
    (hNear : ∀ i x, x ∈ nearD S D → U i x = V i x) :
    CubeSmallFieldOperatorAgreement hG D U V := by
  have hD (x : Fine) (hx : S.ef x ∈ S.Ω 1) : x ∈ D := (hWide.hwide x hx).1
  have hB (i : Fin 4) (x : Fine) (hx : x ∈ D) (_ : x + unit _ i ∈ D) : U i x = V i x :=
    hNear i x (mem_nearD_of_mem hx)
  have hQp := Qpseq_local' hRM hn hD hWide hB
  have hQ := Qseq_local' hRM hn hD hWide hB
  exact ⟨Gp_local hG hNear hQp 1, blockInvD_local hG hNear hQp 1, PsD_local hG hNear hQp 1,
    RsD_local hG hNear hQp 1, GsD_local hG hNear hQp hQ 1 (aC_ne S), DeltaP_local hG hNear hQp 1,
    DeltaAD_local hG hNear hQp hQ 1 (aC_ne S)⟩

section Frame

variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' r : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {q : (WalkBridge.toScales S hM hR).Idx}
variable (hq : (WalkBridge.toDomains S hM hR).InD q)

omit [NeZero N] in
/-- Every bond needed by the local operators stays in the enlarged cube. -/
theorem cube_small_field_clipped_near (ΩD : Set (Tor (ellT S.L S.mT))) :
    let T := (cubeLoc hM hR hme heM (r := r) hq).toSeqDom
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := r) hq ΩD
    let Q := tcube S q.1 (cubeC hM hR (q := q)) (r + 5)
    ∀ x ∈ nearD T (T.ef ⁻¹' Ω), ∀ z, Blocks.dinf z x ≤ 2 → z ∈ Q := by
  intro T Ω Q x hx z hz
  obtain ⟨y, hy, hxy⟩ := hx
  have hy' : y ∈ cubeDir (S := S) hM hR hme heM (r := r) hq := hy.2
  have hx' : x ∈ nearD T (cubeDir (S := S) hM hR hme heM (r := r) hq) :=
    ⟨y, hy', hxy⟩
  exact near_mem_tcube hM hR hme heM (r := r) hq hx' hz

omit [NeZero N] in
/-- The existing local field bound, restricted to the clipped domain,
gives the relative perturbation in the trivial gauge. -/
theorem cube_small_field_clipped_reg (ΩD : Set (Tor (ellT S.L S.mT))) {B : Forms}
    {α α₁ : ℝ} (hα : 0 ≤ α + α₁) :
    let T := (cubeLoc hM hR hme heM (r := r) hq).toSeqDom
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := r) hq ΩD
    let Q := tcube S q.1 (cubeC hM hR (q := q)) (r + 5)
    (∀ i x, x ∈ Q → x + unit _ i ∈ Q → (S.L : ℝ) ^ (q.1 : ℕ) * ‖B i x‖ ≤ 9 * (α + α₁)) →
    (∀ i j x, x ∈ Q → x + unit _ i ∈ Q → x + unit _ j ∈ Q →
      x + unit _ j + unit _ i ∈ Q →
      ((S.L : ℝ) ^ (q.1 : ℕ)) ^ 2 * ‖B i (x + unit _ j) - B i x‖ ≤ 18 * (α + α₁)) →
    RegCovFieldOn T (nearD T (T.ef ⁻¹' Ω)) RelativeAverage.oneC B (18 * (S.L : ℝ)^2 * (α + α₁)) := by
  intro T Ω Q hVal hDiff
  let C := cubeDir (S := S) hM hR hme heM (r := r) hq
  let D := T.ef ⁻¹' Ω
  have hNear (x : Site (SequenceAverages.N0 T)) (hx : x ∈ nearD T D) : x ∈ nearD T C := by
    obtain ⟨y, hy, hxy⟩ := hx
    exact ⟨y, hy.2, hxy⟩
  have hReg := regB hM hR hme heM (r := r) hq hα hVal
    (fun i j x hx hj hi hij => hDiff j i x hx hj hi hij)
  have hL : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
  constructor
  · intro j i x hx h₀ h₁
    have h := hReg.hA j x i (hNear x hx) h₀ h₁
    rw [← div_eq_mul_inv] at h
    simpa only [mul_comm ‖B i x‖] using (le_div_iff₀ (pow_pos hL j)).1 h
  · intro j i k x hx hx' h₀ h₁ _ _
    simp only [RelativeAverage.oneC, Ad_one]
    have h := hReg.hdA j x k i (hNear x hx) (hNear _ hx') h₀ h₁
    rw [← div_eq_mul_inv] at h
    have h' := (le_div_iff₀ (pow_pos hL (2 * j))).1 h
    rw [Nat.mul_comm 2 j, pow_mul, mul_comm] at h'
    exact h'

end Frame

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4200000 in
-- Use the full gauge-trivial propagator conclusion on the one clipped local sequence.
/-- The cube small-field lemma with the thresholds of the checked
gauge-trivial propagator theorem. -/
theorem retained_cube_small_field_theorem_at_reference (R : SeqDom) (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    RetainedCubeSmallFieldTheorem hG R.L := by
  obtain ⟨m_sf, hm_sf, a_sf, δ, B₀, ha_sf, hδ, hB₀, hProp⟩ :=
    retained_propagators_of_gauge_trivial R G hGc hG hconn
  refine ⟨m_sf, hm_sf, a_sf, δ, B₀, ha_sf, hδ, hB₀, ?_⟩
  intro β ε hβ hβ₁ hε hε₁
  obtain ⟨Bβ, hBβ, hE⟩ := hProp β hβ hβ₁
  obtain ⟨B'₀, B'β, hB'₀, hB'β, hP⟩ := hE ε hε hε₁
  refine ⟨Bβ, B'₀, B'β, hBβ, hB'₀, hB'β, ?_⟩
  intro S hSL hM hR e r hme heM hr hSep q hq ΩD hWide U α α₁ hα hα₁ hSmall Q hOn T Ω D
  let loc := cubeLoc hM hR hme heM (r := r) hq
  have he : 2 ≤ e := by omega
  have hSep' : 21 * R.L ≤ T.R := by
    change 21 * R.L ≤ S.L ^ (e - m_sf)
    rwa [← hSL]
  have hT : T.L = R.L := hSL
  have htm : T.mM = m_sf := rfl
  have hSepProd : T.R * T.L ^ T.mM = S.L ^ e := by
    change S.L ^ (e - m_sf) * S.L ^ m_sf = S.L ^ e
    rw [← pow_add]
    congr 1
    omega
  have hWideT : T.IsWide Ω := cube_small_field_clipped_isWide hM hR hme heM hq he hr hWide
  have hWideD : WideDom T D := retainedFluctuation_wideDom_of_isWide hWideT
  refine ⟨⟨htm, hSepProd, hWideT, cube_small_field_regular_sites hM hR hme heM hq hSep ΩD⟩, ?_⟩
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLpos : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hSmall₁ : α + α₁ ≤ 1 / 32 :=
    (hSmall.trans (min_le_left _ _)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
  let αT := 18 * (S.L : ℝ)^2 * (α + α₁)
  have hαT : 0 ≤ αT := by dsimp only [αT]; positivity
  have hαTmax : αT ≤ a_sf := by
    have h := (le_div_iff₀ (mul_pos (by norm_num) (pow_pos hLpos 2))).1
      (hSmall.trans (min_le_right _ _))
    exact (mul_comm _ _).le.trans h
  obtain ⟨B, u, hu, hB, hGauge, hVal, hDiff⟩ := small_field_B G hG hα hα₁ hSmall₁ hOn
  have hRegB := cube_small_field_clipped_reg hM hR hme heM (r := r) hq ΩD (add_nonneg hα hα₁) hVal
    (fun i j x hx hi hj hij => hDiff j i x hx hi hj hij)
  let U₀ : Config N (SequenceAverages.N0 T) := RelativeAverage.oneC.gauge u
  let X := AdF1 u B
  let V := AverageHolo.moveC U₀ (truncD T D X)
  have hRegX : RegCovFieldOn T (nearD T D) U₀ X αT :=
    regCovFieldOn_gauge_of_mem hRegB u hu
  have hX (i : Fin 4) (x : Site (SequenceAverages.N0 T)) (_ : x ∈ nearD T D) :
      X i x ∈ G.lieC := RelativeAverage.Ad_mem_lieC_of_mem G (hu x) (hB i x)
  have hConc := hP T hT htm.ge hSep' Ω hWideD u hu X αT hαT hαTmax hX hRegX
  have hNear := cube_small_field_clipped_near hM hR hme heM (r := r) hq ΩD
  have hn (l : ℕ) : 4 * hS T + 4 ≤ MultiscaleAverages.nn (hS T) T.mT T.k l := by
    unfold MultiscaleAverages.nn
    rw [← L_eq T]
    have hLT := L_eq T
    have hm : 2 ≤ T.mT + (T.k - l) := by have := T.mM_le; omega
    have hPow := Nat.pow_le_pow_right T.Lpos hm
    have hB : 2 * T.L ≤ T.L ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (by have := T.three_le_L; omega)
    exact (show 4 * hS T + 4 ≤ 2 * (2 * T.L) by omega).trans
      (Nat.mul_le_mul_left 2 (hB.trans hPow))
  have hRM : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have hNat : 2 * T.L ≤ T.R := by rw [hT]; omega
    exact_mod_cast hNat.trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  have hWithin (i : Fin 4) (x : Site (SequenceAverages.N0 T)) (hx : x ∈ nearD T D) :
      x ∈ Q ∧ x + unit _ i ∈ Q :=
    ⟨hNear x hx x ((dinf_self'' T x).le.trans (by decide)),
      hNear x hx (x + unit _ i) ((dinf_add_unit x i).trans (by decide))⟩
  refine ⟨B, u, hu, hB, fun i x hx hx' => ⟨hGauge i x hx hx', hVal i x hx hx'⟩,
    (fun i j x hx hi hj hij => hDiff j i x hx hi hj hij), hConc, ?_, ?_⟩
  · apply cube_small_field_operators_agree hG D U V hRM hn hWideD
    intro i x hx
    obtain ⟨hx₀, hx₁⟩ := hWithin i x hx
    have hMove : (AverageHolo.moveC RelativeAverage.oneC (truncD T D B)).gauge u = V :=
      truncated_moveC_gauge T D RelativeAverage.oneC B u
    have hNearFrame : (AverageHolo.moveC RelativeAverage.oneC (truncD T D B)).gauge u i x =
        (cfgX B).gauge u i x := by
      have hTr : truncD T D B i x = B i x := truncD_of_mem hx
      simp only [Config.gauge, AverageHolo.moveC, RelativeAverage.oneC, cfgX, hTr, mul_one]
      rfl
    exact (hGauge i x hx₀ hx₁).trans (hNearFrame.symm.trans (congrFun (congrFun hMove i) x))
  · intro U' hU'
    exact cube_small_field_operators_agree hG D U U' hRM hn hWideD
      (fun i x hx => hU' i x (hWithin i x hx).1 (hWithin i x hx).2)

/-- The local-sequence lemma with thresholds depending on the lattice
scale and the gauge group before the ambient sequence is chosen. -/
theorem retained_cube_small_field_theorem (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) :
    RetainedCubeSmallFieldTheorem hG L := by
  classical
  by_cases h : ∃ R : SeqDom, R.L = L
  · obtain ⟨R, rfl⟩ := h
    exact retained_cube_small_field_theorem_at_reference R G hG hGc hconn
  · refine ⟨2, le_rfl, 1, 1, 0, by norm_num, by norm_num, le_rfl, ?_⟩
    intro β ε _ _ _ _
    refine ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, ?_⟩
    intro S hSL
    exact (h ⟨S, hSL⟩).elim

end

end CoreLean.WalkLocal
