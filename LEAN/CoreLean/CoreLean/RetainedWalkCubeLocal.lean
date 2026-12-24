module

public import CoreLean.RetainedCubeSmallField
public import CoreLean.WalkDistance
public import CoreLean.WalkSmallThm

@[expose] public section

/-! Local scales, blocks and Dirichlet sites for the operators in clause (ii) of `lem:walk-cube`. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge SmallFieldBlocks SFBox
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- The local blocks and Dirichlet sites agree with the ambient ones on
the third enlargement. The local distance dominates the ambient distance. -/
structure RetainedWalkCubeLocalGeometry (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    (ΩD : Set (Tor (ellT S.L S.mT))) : Prop where
  scale : ∀ x ∈ tcube S q.1 (cubeC hM hR (q := q)) 3,
    ((cubeLoc hM hR hme heM (r := 0) hq).toSeqDom).toDomSeq.sc x = S.toDomSeq.sc x
  block : ∀ x ∈ tcube S q.1 (cubeC hM hR (q := q)) 3,
    bc ((cubeLoc hM hR hme heM (r := 0) hq).toSeqDom).toDomSeq x = bc S.toDomSeq x
  blockSites : ∀ x ∈ tcube S q.1 (cubeC hM hR (q := q)) 3,
    let T := (cubeLoc hM hR hme heM (r := 0) hq).toSeqDom.toDomSeq
    Blk T (T.sc x) (bc T x) = Blk S.toDomSeq (S.toDomSeq.sc x) (bc S.toDomSeq x)
  clipped : ∀ x ∈ tcube S q.1 (cubeC hM hR (q := q)) 3,
    S.ef x ∈ cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD ↔ S.ef x ∈ ΩD
  distance : ∀ x y : Fine, S.dF x y ≤ (cubeLoc hM hR hme heM (r := 0) hq).toSeqDom.dF x y

private theorem half_grid_bound {p s : ℝ} (hs : 0 < s) {P R : ℕ}
    (hp : p = (P : ℝ) * s) (i : ℤ)
    (h : ‖((((i : ℝ) - 1 / 2) * s : ℝ) : AddCircle p)‖ < R * s + s / 2) :
    ‖((((i : ℝ) - 1 / 2) * s : ℝ) : AddCircle p)‖ ≤ R * s - s / 2 := by
  let u : ℤ := round (p⁻¹ * (((i : ℝ) - 1 / 2) * s))
  let k : ℤ := i - u * P
  have he : ((i : ℝ) - 1 / 2) * s - (u : ℝ) * p = ((k : ℝ) - 1 / 2) * s := by
    rw [hp]
    push_cast [k]
    ring
  have hn : ‖((((i : ℝ) - 1 / 2) * s : ℝ) : AddCircle p)‖ = |(k : ℝ) - 1 / 2| * s := by
    rw [AddCircle.norm_eq p]
    change |((i : ℝ) - 1 / 2) * s - (u : ℝ) * p| = _
    rw [he, abs_mul, abs_of_pos hs]
  rw [hn] at h ⊢
  have hk : |(k : ℝ) - 1 / 2| < R + 1 / 2 := by nlinarith
  have hlo : -(R : ℤ) < k := by
    exact_mod_cast (show -(R : ℝ) < (k : ℝ) by have := (abs_lt.mp hk).1; linarith)
  have hhi : k < (R : ℤ) + 1 := by
    exact_mod_cast (show (k : ℝ) < (R : ℝ) + 1 by have := (abs_lt.mp hk).2; linarith)
  have hlo' : -(R : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show -(R : ℤ) + 1 ≤ k by omega)
  have hhi' : (k : ℝ) ≤ R := by exact_mod_cast (show k ≤ (R : ℤ) by omega)
  have habs : |(k : ℝ) - 1 / 2| ≤ R - 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith [mul_le_mul_of_nonneg_right habs hs.le]

private theorem cell_subset_walk_three
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {q : (toScales S hM hR).Idx} {m n : ℕ}
    (hmn : m + n ≤ S.mM + (q.1 : ℕ))
    {x : Fine} (hx : x ∈ tcube S q.1 (cubeC hM hR (q := q)) 3)
    {g : Tor (ellT S.L S.mT)}
    (hg : g ∈ Lat (ellT S.L S.mT) (((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n))
    (hxg : S.ef x ∈ cell (((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n) g) :
    cell (((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n) g ⊆
      Metric.closedBall (cubeC hM hR (q := q)) (4 * sM S q.1) := by
  let s := ((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n
  let j := (q.1 : ℕ)
  let K := S.L ^ (S.mM + j - (m + n))
  let P := 2 * S.L ^ (S.mT + S.k - (m + n))
  let c := cubeC hM hR (q := q)
  have hj : j ≤ S.k := Nat.lt_succ_iff.mp q.1.2
  have hs : 0 < s := by
    have := sp_pos (k := S.k) S.Lpos n
    have : 0 < S.L ^ m := pow_pos S.Lpos _
    dsimp only [s]
    positivity
  have hperiod : ellT S.L S.mT = (P : ℝ) * s := by
    have hpow : (S.L : ℝ) ^ (S.mT + S.k) =
        (S.L : ℝ) ^ (S.mT + S.k - (m + n)) * (S.L : ℝ) ^ m * (S.L : ℝ) ^ n := by
      simp only [← pow_add]
      congr 1
      have := S.mM_le
      omega
    rw [ellT_eq_N S.Lpos (SequenceAverages.N0_eq S), SequenceAverages.N0_eq]
    simp only [P, s, sp, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
    rw [hpow]
    ring
  have hside : sM S j = (K : ℝ) * s := by
    have hpow : (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ j =
        (S.L : ℝ) ^ (S.mM + j - (m + n)) * (S.L : ℝ) ^ m * (S.L : ℝ) ^ n := by
      simp only [← pow_add]
      congr 1
      omega
    simp only [K, sM, s, sp, Nat.cast_pow]
    linear_combination eta S.L S.k * hpow
  have hx' : ‖S.ef x - c‖ ≤ 4 * sM S j := by
    have hx' : dist (S.ef x) c ≤ ((3 : ℕ) + 1 : ℝ) * sM S j := hx
    simpa only [dist_eq_norm, Nat.cast_ofNat, show (3 : ℝ) + 1 = 4 by norm_num] using hx'
  have hcent (ν : Fin 4) : ‖g ν - c ν‖ ≤ 4 * sM S j - s / 2 := by
    obtain ⟨r, hr⟩ := hg ν
    obtain ⟨h, hh⟩ : Odd K := S.L_odd.pow
    let u : ℤ := r - (q.2 ν).val * (K : ℤ) - (h : ℤ)
    have hc : c ν = (((sM S j * (((q.2 ν).val : ℝ) + 1 / 2)) : ℝ) : AddCircle (ellT S.L S.mT)) := rfl
    have hdiff : g ν - c ν = (((((u : ℝ) - 1 / 2) * s) : ℝ) : AddCircle (ellT S.L S.mT)) := by
      rw [hc, hr, ← AddCircle.coe_sub, hside]
      congr 1
      have hh' : (K : ℝ) = 2 * (h : ℝ) + 1 := by exact_mod_cast hh
      simp only [u, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      linear_combination -(s / 2) * hh'
    have htri : ‖g ν - c ν‖ ≤ ‖S.ef x ν - g ν‖ + ‖S.ef x ν - c ν‖ := by
      rw [show g ν - c ν = -(S.ef x ν - g ν) + (S.ef x ν - c ν) by abel]
      exact (norm_add_le _ _).trans_eq (by rw [norm_neg])
    have hxg' := fine_lt_half S (m := m) (n := n) x hg hxg ν
    have hxc := (norm_le_pi_norm (S.ef x - c) ν).trans hx'
    change ‖S.ef x ν - c ν‖ ≤ _ at hxc
    have hlt : ‖g ν - c ν‖ < (4 * K : ℕ) * s + s / 2 := by
      push_cast
      rw [hside] at hxc
      dsimp only [s] at hxc hxg' ⊢
      linarith
    rw [hdiff] at hlt ⊢
    have hb := half_grid_bound hs hperiod u hlt
    rw [hside]
    push_cast at hb
    linarith
  intro z hz
  have hz' : ‖z - g‖ ≤ s / 2 := mem_cell.mp hz
  rw [Metric.mem_closedBall, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity [sM_pos (S := S) j])).2
  intro ν
  have hν := (norm_le_pi_norm (z - g) ν).trans hz'
  change ‖z ν - g ν‖ ≤ _ at hν
  change ‖z ν - c ν‖ ≤ _
  rw [show z ν - c ν = (z ν - g ν) + (g ν - c ν) by abel]
  exact (norm_add_le _ _).trans (by linarith [hcent ν])

/-- The full third enlargement has the same domains at fine sites.
At the outer rim of the cube the grid alignment keeps the entire fine
cell in the radius-four ball. -/
theorem retained_walk_cube_domains
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    {x : Fine} (hx : x ∈ tcube S q.1 (cubeC hM hR (q := q)) 3) (n : ℕ) :
    S.ef x ∈ (cubeLoc hM hR hme heM (r := 0) hq).Ωl n ↔ S.ef x ∈ S.Ω n := by
  let D := cubeLoc hM hR hme heM (r := 0) hq
  let j := (q.1 : ℕ)
  have hj : j ≤ S.k := Nat.lt_succ_iff.mp q.1.2
  let c := cubeC hM hR (q := q)
  have hcov : dist (S.ef x) c ≤ 4 * sM S j := by
    have := (show dist (S.ef x) c ≤ ((3 : ℕ) + 1 : ℝ) * sM S j from hx)
    norm_num at this
    exact this
  refine ⟨fun h => Ωl_subset hM hR hme heM (r := 0) hq (by decide) n h, ?_⟩
  intro hxΩ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LocalSpec.Ωl]
  have hnK : n ≤ S.k := by
    by_contra! h
    exact (S.Ω_top n h ▸ hxΩ).elim
  have hnJ : n ≤ j + 1 := by
    by_contra! h
    have hW := isWalkCube_of_InD hM hR hq
    have hs := sM_pos (S := S) j
    have hnear : dist (S.ef x) c ≤ 10 * sM S j := by linarith only [hcov, hs]
    exact near_not_mem_succ2 hR hW hnear (S.Ω_anti (by omega : j + 2 ≤ n) hxΩ)
  obtain ⟨C, hC, hΩ⟩ := S.cubes n hn hnK
  obtain ⟨G, hGC, hxG⟩ := Set.mem_iUnion₂.1 (hΩ ▸ hxΩ)
  obtain ⟨g, hg, hxg⟩ := cells_cover (D.sl_pos n) (S.ef x)
  have hm : m' + (S.mM - m') = S.mM := by omega
  have hgΩ := own_cell_subset S (m := m') (d := S.mM - m') (n := n)
    (by rw [hm]; exact Nat.add_le_add S.mM_le hnK) x
    (by simpa only [hm] using hC hGC) (by simpa only [hm] using hxG) hg hxg
  have hball := cell_subset_walk_three hM hR (m := m') (n := n) (by omega) hx hg hxg
  rw [D.Ωl_of_ne hn.ne']
  refine Set.mem_iUnion₂.2 ⟨g, ⟨hg, ?_⟩, hxg⟩
  intro z hz
  have hzΩ : z ∈ S.Ω n := by
    rw [hΩ]
    exact Set.mem_iUnion₂.2 ⟨G, hGC, by simpa only [hm] using hgΩ hz⟩
  have hz4 : dist z c ≤ 4 * sM S j := Metric.mem_closedBall.mp (hball hz)
  have hρ : (5 : ℝ) * sM S j ≤ D.ρ n := by
    show (5 : ℝ) * sM S j ≤ (5 + (0 : ℕ) : ℝ) * sM S j +
      2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico n j, sp S.L S.k i
    simp only [Nat.cast_zero, add_zero]
    have hsum : 0 ≤ ∑ i ∈ Finset.Ico n j, sp S.L S.k i :=
      Finset.sum_nonneg fun i _ => (sp_pos S.Lpos i).le
    exact le_add_of_nonneg_right (by positivity)
  have hzρ : z ∈ Metric.closedBall c (D.ρ n) := by
    exact Metric.mem_closedBall.mpr (by linarith only [hz4, hρ, sM_pos (S := S) j])
  rcases lt_trichotomy n j with hlt | heq | hgt
  · rw [D.tgt_lt hlt]
    exact hzρ
  · subst n
    change z ∈ D.tgt D.j
    rw [D.tgt_eq]
    exact ⟨hzρ, hzΩ⟩
  · have heq : n = j + 1 := by omega
    subst n
    change z ∈ D.tgt (D.j + 1)
    rw [D.tgt_succ]
    refine ⟨Metric.mem_closedBall.mpr ?_, hzΩ⟩
    change dist z c ≤ (4 + (0 : ℕ) : ℝ) * sM S j
    simpa using hz4

/-- Block centres, scales, clipped sites and distances for the local
operators of the retained walk cube. -/
theorem retained_walk_cube_local_geometry
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    (ΩD : Set (Tor (ellT S.L S.mT))) :
    RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD := by
  have hscale (x : Fine) (hx : x ∈ tcube S q.1 (cubeC hM hR (q := q)) 3) :=
    sc_local_eq (cubeLoc hM hR hme heM (r := 0) hq) (retained_walk_cube_domains hM hR hme heM hq hx)
  have hblock (x : Fine) (hx : x ∈ tcube S q.1 (cubeC hM hR (q := q)) 3) :
      bc (cubeLoc hM hR hme heM (r := 0) hq).toSeqDom.toDomSeq x = bc S.toDomSeq x := by
    unfold bc
    rw [hscale x hx]
    rfl
  refine ⟨hscale, hblock, ?_, ?_, dF_cube_ge hM hR hme heM hq (by decide : 0 ≤ 4)⟩
  · intro x hx
    dsimp only
    rw [Blk, Blk, hscale x hx, hblock x hx]
    rfl
  · intro x hx
    have hdist : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 4 * sM S q.1 := by
      have := (show dist (S.ef x) (cubeC hM hR (q := q)) ≤ ((3 : ℕ) + 1 : ℝ) * sM S q.1 from hx)
      norm_num at this
      exact this
    have hρ : (5 : ℝ) * sM S q.1 ≤ (cubeLoc hM hR hme heM (r := 0) hq).ρ 0 := by
      show (5 : ℝ) * sM S q.1 ≤ (5 + (0 : ℕ) : ℝ) * sM S q.1 +
        2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i
      simp only [Nat.cast_zero, add_zero]
      have hsum : 0 ≤ ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i :=
        Finset.sum_nonneg fun i _ => (sp_pos S.Lpos i).le
      exact le_add_of_nonneg_right (by positivity)
    have hwithin : dist (S.ef x) (cubeC hM hR (q := q)) ≤ (cubeLoc hM hR hme heM (r := 0) hq).ρ 0 :=
      by linarith only [hdist, hρ, sM_pos (S := S) q.1]
    exact and_iff_left hwithin

/-- Local bounds with an exponential distance factor use the ambient
exponential factor with the same rate. -/
theorem RetainedWalkCubeLocalGeometry.exp_decay
    {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {e m' : ℕ} {hme : m' + 1 ≤ e} {heM : e + 1 ≤ S.mM}
    {q : (toScales S hM hR).Idx} {hq : (toDomains S hM hR).InD q}
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (h : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {δ : ℝ} (hδ : 0 ≤ δ) (x y : Fine) :
    Real.exp (-(δ * (cubeLoc hM hR hme heM (r := 0) hq).toSeqDom.dF x y)) ≤
      Real.exp (-(δ * S.dF x y)) := by
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (h.distance x y) hδ))

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

private theorem smallOn_restrict {G : GaugeGroup N} {j : ℕ} {Q Q' : Set Fine}
    (h : Q' ⊆ Q) {U : Config N (SequenceAverages.N0 S)} {α α₁ : ℝ}
    (hSmall : SmallOn G S j Q U α α₁) : SmallOn G S j Q' U α α₁ := by
  obtain ⟨U₀, A', A, v, hv, hA, hA', hU, hGauge, hVal, hDiff⟩ := hSmall
  exact ⟨U₀, A', A, v, hv, hA, hA',
    fun μ x hx hy => hU μ x (h hx) (h hy),
    fun μ x hx hy => hGauge μ x (h hx) (h hy),
    fun μ x hx hy => hVal μ x (h hx) (h hy),
    fun μ ν x hx hy hz hw => hDiff μ ν x (h hx) (h hy) (h hz) (h hw)⟩

/-- Clause (ii) at the physical cube. The choices of the small-field
threshold and propagator constants are independent of the retained cube. -/
def RetainedWalkCubeLocalTheorem [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (L : ℕ) : Prop :=
  ∃ m_sf : ℕ, 2 ≤ m_sf ∧
    ∃ a_sf δ B₀ : ℝ, 0 < a_sf ∧ 0 < δ ∧ 0 ≤ B₀ ∧
    ∀ β ε : ℝ, 0 ≤ β → β < 1 → 0 < ε → ε ≤ 1 →
    ∃ Bβ B'₀ B'β : ℝ, 0 ≤ Bβ ∧ 0 ≤ B'₀ ∧ 0 ≤ B'β ∧
    ∀ S : SeqDom, S.L = L →
    ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
      {e : ℕ} (hme : m_sf + 1 ≤ e) (heM : e + 1 ≤ S.mM),
      21 * S.L ≤ S.L ^ (e - m_sf) →
    ∀ (q : (toScales S hM hR).Idx) (hq : (toDomains S hM hR).InD q)
      (ΩD : Set (Tor (ellT S.L S.mT))), S.IsWide ΩD →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ →
      α + α₁ ≤ min (1 / (32 * (S.L : ℝ))) (a_sf / (18 * (S.L : ℝ) ^ 2)) →
      SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 9) U α α₁ →
      RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD ∧
      let T := (cubeLoc hM hR hme heM (r := 0) hq).toSeqDom
      let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
      ∃ (B : Form1 N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → Matˣ),
        (∀ x, u x ∈ G.carrier) ∧
        (∀ i x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
          x + unit _ i ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
          U i x = (cfgX B).gauge u i x) ∧
        let V : Config N (SequenceAverages.N0 T) := RelativeAverage.oneC.gauge u
        let A := AdF1 u B
        RetainedPropagatorConclusion (S := T) hG Ω V A δ β ε B₀ Bβ B'₀ B'β ∧
        CubeSmallFieldOperatorAgreement (S := T) hG (T.ef ⁻¹' Ω) U
          (AverageHolo.moveC V (SFBounds.truncD T (T.ef ⁻¹' Ω) A))

/-- Restrict the walk-small bounds from the ninth enlargement and use the
small-field theorem on the fifth enlargement of the same cube. -/
theorem retained_walk_cube_local_theorem [NeZero N] (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) :
    RetainedWalkCubeLocalTheorem hG L := by
  obtain ⟨m_sf, hm, a_sf, δ, B₀, ha, hδ, hB₀, hcube⟩ :=
    retained_cube_small_field_theorem G hG hGc hconn L
  refine ⟨m_sf, hm, a_sf, δ, B₀, ha, hδ, hB₀, ?_⟩
  intro β ε hβ₀ hβ₁ hε₀ hε₁
  obtain ⟨Bβ, B'₀, B'β, hBβ, hB'₀, hB'β, hcube⟩ := hcube β ε hβ₀ hβ₁ hε₀ hε₁
  refine ⟨Bβ, B'₀, B'β, hBβ, hB'₀, hB'β, ?_⟩
  intro S hL hM hR e hme heM hSep q hq ΩD hWide U α α₁ hα hα₁ hsum hSmall
  have hinner := smallOn_restrict (tcube_mono S q.1 (cubeC hM hR (q := q)) (by decide : 5 ≤ 9)) hSmall
  obtain ⟨_, B, u, hu, _, hEq, _, hProp, hAgree, _⟩ :=
    hcube S hL hM hR (r := 0) hme heM (by decide) hSep q hq ΩD hWide U α α₁ hα hα₁ hsum hinner
  exact ⟨retained_walk_cube_local_geometry hM hR hme heM hq ΩD,
    B, u, hu, fun i x hx hx' => (hEq i x hx hx').1, hProp, hAgree⟩

end

end CoreLean.WalkLocal
