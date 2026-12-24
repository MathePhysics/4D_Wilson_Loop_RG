module

public import CoreLean.WalkOneCube
public import CoreLean.BlockWalksIII
public import CoreLean.BlockInverseSpacing
public import CoreLean.SFGeometry
public import CoreLean.LayerBonds

@[expose] public section

/-!
# `lem:one-cube`: terms of one cube

BALABAN_CORE.tex, l. 10013. For maps `𝒯_□` with (W2) for the walk `(□)` whose block norms vanish off `□`, which read the
input on `□`, and with `[𝒯_□f]_y ≤ ba_j^p sup_{y' ∈ 𝐁 ∩ □}[f]_{y'}` on `□` (`□ ∈ 𝒟_j`), the `𝒯_□` with the walks `(□)`
form a family with `(L^{|p|}e^{2LM_wδ₀}b, p, δ₀/4)`, and with `(L^{|p|}e^{2L²δ₀}b, p, δ₀/4)` if the supremum runs over
`|y - y'|_∞ ≤ 2La_j` only.

* `dF_le_cube`: for sites `y, y'` of `□`, the segment from `y` to `y'` stays within `3M_wa_j` of the centre, hence in
  `Ω_{j-1}`, where the weight is at most `a_{j-1}^{-1} = L/a_j`; so `d(y, y') ≤ 4L|y - y'|_∞/a_j`;
* `dF_le_cube_side`, `dF_le_cube_near`: `d(y, y') ≤ 8LM_w` on `□`, and `≤ 8L²` if `|y - y'|_∞ ≤ 2La_j`;
* `aj_zpow_le`: `a_j^p ≤ L^{|p|}a_{j(y)}^p` for `y ∈ □` (`j - 1 ≤ j(y) ≤ j + 1`, `scale_of_enl0`);
* `OneCubeStatementT`, `one_cube`: the lemma, by `WalkOneCube.oneCube_family_near` with `D₀ = 8LM_w` or `8L²` and the
  rate `δ₀/4`. The statement differs from `OneCubeStatement` in two places: the holomorphy of (W2) is the one along
  the `𝔤^c`-valued families (`IsWalkFamily.holo`), not in all matrix directions; and "`𝒯_□f` depends on `f` on `□`
  only" is used for the restriction to `□̃⁴`, which needs the restrictions of the input kind to be compatible
  (`κ₁.rest X ∘ κ₁.rest Y = κ₁.rest X` for `X ⊆ Y`), a hypothesis.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity Blocks

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))}

local notation "Fine" => Site (SequenceAverages.N0 S)

/-- **The weighted distance in a cube of `𝒟`**: `d(y, y') ≤ 4L|y - y'|_∞/a_j` for sites `y, y'` of `□ ∈ 𝒟_j`. -/
lemma dF_le_cube (hD : GridDirichlet S hM hR ΩD) (hR4 : 4 * S.L ≤ S.R) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {y y' : Fine} (hy : y ∈ enl q 0) (hy' : y' ∈ enl q 0) :
    S.dF y y' ≤ 4 * S.L * ((dinf y y' : ℝ) * eta S.L S.k) / sp S.L S.k q.1 := by
  set j : ℕ := (q.1 : ℕ)
  have hs := sM_pos (S := S) j
  have he := eta_pos (k := S.k) S.Lpos
  have hsp : 0 < sp S.L S.k j := Lattices.sp_pos (k := S.k) S.Lpos j
  have hyc : dist (S.ef y) (cubeC hM hR (q := q)) ≤ sM S j := by
    have : dist (S.ef y) (cubeC hM hR (q := q)) ≤ (((0 : ℕ) : ℝ) + 1) * sM S j := hy
    simpa using this
  have hy'c : dist (S.ef y') (cubeC hM hR (q := q)) ≤ sM S j := by
    have : dist (S.ef y') (cubeC hM hR (q := q)) ≤ (((0 : ℕ) : ℝ) + 1) * sM S j := hy'
    simpa using this
  have hdd : (dinf y y' : ℝ) * eta S.L S.k ≤ 2 * sM S j := by
    rw [dinf_eta_eq_dist hM hR]
    calc dist (S.ef y) (S.ef y') ≤ dist (S.ef y) (cubeC hM hR (q := q)) + dist (cubeC hM hR (q := q)) (S.ef y') :=
          dist_triangle _ _ _
      _ ≤ 2 * sM S j := by rw [dist_comm (cubeC hM hR (q := q))]; linarith
  -- the segment from `y` to `y'` lies in `Ω_{j-1}`
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      projT (ellT S.L S.mT) (S.lift y + t • S.dlift y y') ∈ (S.toContSeq).D.Ω (j - 1) := by
    intro t ht
    rw [D_Ω]
    rcases Nat.eq_zero_or_pos j with h0 | h1
    · rw [h0, Nat.zero_sub, S.Ω_zero]; trivial
    · refine near_mem_prev_gen (ρ := 3) ?_ (isWalkCube_of_InD hM hR (inD_of_inDdir S hM hR hD hq)) h1 ?_
      · have : ((4 * S.L : ℕ) : ℝ) ≤ (S.R : ℝ) := by exact_mod_cast hR4
        push_cast at this; linarith
      · calc dist (projT (ellT S.L S.mT) (S.lift y + t • S.dlift y y')) (cubeC hM hR (q := q))
            ≤ dist (projT (ellT S.L S.mT) (S.lift y + t • S.dlift y y')) (S.ef y) +
                dist (S.ef y) (cubeC hM hR (q := q)) := dist_triangle _ _ _
          _ ≤ (dinf y y' : ℝ) * eta S.L S.k + sM S j := add_le_add (S.dist_seg_le y y' ht) hyc
          _ ≤ 3 * sM S j := by linarith
  have h := wdist_seg_le (S.toContSeq).D (S.lift y) (S.dlift y y') (j - 1) hmem
  rw [projT_lift, projT_lift_dlift, sum_abs_dlift, D_a] at h
  have hd1 : (d1 y y' : ℝ) ≤ 4 * dinf y y' := by exact_mod_cast S.d1_le_four_dinf y y'
  -- `a_{j-1}^{-1} ≤ L/a_j`
  have hspj : (sp S.L S.k (j - 1))⁻¹ ≤ S.L / sp S.L S.k j := by
    have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    rcases Nat.eq_zero_or_pos j with h0 | h1
    · rw [h0, Nat.zero_sub, div_eq_mul_inv]
      exact le_mul_of_one_le_left (inv_nonneg.2 (Lattices.sp_pos (k := S.k) S.Lpos 0).le) hL1
    · obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [hi, Nat.add_sub_cancel, sp_succ, div_mul_cancel_left₀ (by have := S.Lpos; positivity : (S.L : ℝ) ≠ 0)]
  calc S.dF y y' = (wdist (S.toContSeq).D (S.ef y) (S.ef y')).toReal := rfl
    _ ≤ (sp S.L S.k (j - 1))⁻¹ * ((d1 y y' : ℝ) * eta S.L S.k) :=
        ENNReal.toReal_le_of_le_ofReal (mul_nonneg (inv_nonneg.2 (Lattices.sp_pos (k := S.k) S.Lpos _).le)
          (mul_nonneg (Nat.cast_nonneg _) he.le)) h
    _ ≤ S.L / sp S.L S.k j * (4 * ((dinf y y' : ℝ) * eta S.L S.k)) := by
        refine mul_le_mul hspj ?_ (by positivity) (by positivity)
        nlinarith
    _ = 4 * S.L * ((dinf y y' : ℝ) * eta S.L S.k) / sp S.L S.k q.1 := by ring

/-- `d(y, y') ≤ 8LM_w` on `□`. -/
lemma dF_le_cube_side (hD : GridDirichlet S hM hR ΩD) (hR4 : 4 * S.L ≤ S.R) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {y y' : Fine} (hy : y ∈ enl q 0) (hy' : y' ∈ enl q 0) :
    S.dF y y' ≤ 8 * S.L * (S.L : ℝ) ^ S.mM := by
  refine (dF_le_cube hD hR4 hq hy hy').trans ?_
  have hsp : 0 < sp S.L S.k q.1 := Lattices.sp_pos (k := S.k) S.Lpos q.1
  have hdd : (dinf y y' : ℝ) * eta S.L S.k ≤ 2 * sM S q.1 := by
    rw [dinf_eta_eq_dist hM hR]
    have h1 : dist (S.ef y) (cubeC hM hR (q := q)) ≤ (((0 : ℕ) : ℝ) + 1) * sM S q.1 := hy
    have h2 : dist (S.ef y') (cubeC hM hR (q := q)) ≤ (((0 : ℕ) : ℝ) + 1) * sM S q.1 := hy'
    have := dist_triangle (S.ef y) (cubeC hM hR (q := q)) (S.ef y')
    rw [dist_comm (cubeC hM hR (q := q))] at this
    push_cast at h1 h2
    linarith
  rw [div_le_iff₀ hsp]
  unfold sM at hdd
  push_cast at hdd
  have hL : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
  nlinarith

/-- `d(y, y') ≤ 8L²` on `□` if `|y - y'|_∞ ≤ 2La_j`. -/
lemma dF_le_cube_near (hD : GridDirichlet S hM hR ΩD) (hR4 : 4 * S.L ≤ S.R) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {y y' : Fine} (hy : y ∈ enl q 0) (hy' : y' ∈ enl q 0)
    (hyy : (dinf y y' : ℝ) ≤ 2 * S.L * (S.L : ℝ) ^ (q.1 : ℕ)) :
    S.dF y y' ≤ 8 * (S.L : ℝ) ^ 2 := by
  refine (dF_le_cube hD hR4 hq hy hy').trans ?_
  have hsp : 0 < sp S.L S.k q.1 := Lattices.sp_pos (k := S.k) S.Lpos q.1
  have he := eta_pos (k := S.k) S.Lpos
  have hspe : sp S.L S.k q.1 = (S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k := by unfold sp; ring
  rw [div_le_iff₀ hsp, hspe]
  have hL : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
  have h := mul_le_mul_of_nonneg_right hyy he.le
  have h4 : 0 ≤ 4 * (S.L : ℝ) := by positivity
  calc 4 * (S.L : ℝ) * ((dinf y y' : ℝ) * eta S.L S.k)
      ≤ 4 * S.L * (2 * S.L * (S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k) := mul_le_mul_of_nonneg_left h h4
    _ = 8 * (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k) := by ring

/-- `a_j^p ≤ L^{|p|}a_{j(y)}^p` for the sites `y` of `□ ∈ 𝒟_j`, whose scales are `j - 1`, `j`, or `j + 1`. -/
lemma aj_zpow_le (hD : GridDirichlet S hM hR ΩD) (hR2 : 2 * S.L ≤ S.R) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {y : Fine} (hy : y ∈ enl q 0) (p : ℤ) :
    (SequenceAverages.a0 S * (S.L : ℝ) ^ (q.1 : ℕ)) ^ p ≤
      (S.L : ℝ) ^ p.natAbs * vectorBlockSpacing S y ^ p := by
  obtain ⟨h1, h2⟩ := scale_of_enl0 hD hq hR2 hy
  set j : ℕ := (q.1 : ℕ)
  set s : ℕ := S.toDomSeq.sc y
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL0 : (0 : ℝ) < S.L := by linarith
  have ha0 : 0 < SequenceAverages.a0 S := by
    have := vectorBlockSpacing_pos S y
    unfold vectorBlockSpacing at this
    exact pos_of_mul_pos_left this (by positivity)
  have e : SequenceAverages.a0 S * (S.L : ℝ) ^ j =
      vectorBlockSpacing S y * (S.L : ℝ) ^ ((j : ℤ) - s) := by
    unfold vectorBlockSpacing
    rw [mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hL0.ne']
    congr 2; ring
  rw [e, mul_zpow, ← zpow_mul, mul_comm ((S.L : ℝ) ^ p.natAbs)]
  refine mul_le_mul_of_nonneg_left ?_ (zpow_pos (vectorBlockSpacing_pos S y) _).le
  rw [← zpow_natCast]
  refine zpow_le_zpow_right₀ hL1 ?_
  have hm : |(j : ℤ) - s| ≤ 1 := abs_le.mpr ⟨by omega, by omega⟩
  calc ((j : ℤ) - s) * p ≤ |((j : ℤ) - s) * p| := le_abs_self _
    _ = |(j : ℤ) - s| * |p| := abs_mul _ _
    _ ≤ 1 * |p| := mul_le_mul_of_nonneg_right hm (abs_nonneg _)
    _ = (p.natAbs : ℤ) := by rw [one_mul, Int.natCast_natAbs]

open Classical in
/-- **The bound (W1) of one cube** from a supremum bound over a set `P` of points at the walk distance at most `D` from
`y`: `[𝒯f]_y ≤ e^{δD}c Σ_{y' ∈ P}e^{-δd_ω(y, y')}[f]_{y'}`. -/
lemma oneCube_bound_at {M₀ : Bp S → ℝ} (hM0 : ∀ y, 0 ≤ M₀ y) {P : Bp S → Prop}
    {dw : Fine → Fine → ℝ} {Dm δ : ℝ} (hδ : 0 ≤ δ) {y : Bp S} (hd : ∀ y' : Bp S, P y' → dw y.1 y'.1 ≤ Dm)
    {t c : ℝ} (_hc : 0 ≤ c) (ht : ∀ M, (∀ y' : Bp S, P y' → M₀ y' ≤ M) → t ≤ c * M) :
    t ≤ Real.exp (δ * Dm) * c *
      ∑ y' ∈ Finset.univ.filter P, Real.exp (-(δ * dw y.1 y'.1)) * M₀ y' := by
  have key : ∀ y' : Bp S, P y' →
      M₀ y' ≤ Real.exp (δ * Dm) * ∑ z ∈ Finset.univ.filter P, Real.exp (-(δ * dw y.1 z.1)) * M₀ z := by
    intro y' hy'
    have h1 : Real.exp (-(δ * dw y.1 y'.1)) * M₀ y' ≤
        ∑ z ∈ Finset.univ.filter P, Real.exp (-(δ * dw y.1 z.1)) * M₀ z :=
      Finset.single_le_sum (f := fun z : Bp S => Real.exp (-(δ * dw y.1 z.1)) * M₀ z)
        (fun z _ => mul_nonneg (Real.exp_pos _).le (hM0 z)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy'⟩)
    have h2 : M₀ y' ≤ Real.exp (δ * Dm) * (Real.exp (-(δ * dw y.1 y'.1)) * M₀ y') := by
      rw [← mul_assoc, ← Real.exp_add]
      have : 0 ≤ δ * Dm + -(δ * dw y.1 y'.1) := by
        have := mul_le_mul_of_nonneg_left (hd y' hy') hδ
        linarith
      calc M₀ y' = 1 * M₀ y' := (one_mul _).symm
        _ ≤ Real.exp (δ * Dm + -(δ * dw y.1 y'.1)) * M₀ y' :=
          mul_le_mul_of_nonneg_right (Real.one_le_exp this) (hM0 y')
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
  calc t ≤ c * (Real.exp (δ * Dm) * ∑ z ∈ Finset.univ.filter P, Real.exp (-(δ * dw y.1 z.1)) * M₀ z) :=
        ht _ key
    _ = _ := by ring

local notation "Fsp" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
  Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)

open Classical in
/-- **The terms of one cube form a family of walk terms**, for a supremum bound over the points `y'` of `□` with a
property `P_□(y, y')` (every point having it with itself) at the weighted distance at most `D₀` from `y`; the constants
are `(L^{|p|}e^{δD₀}b, p, δ)`. -/
theorem one_cube_family_sup (G : GaugeGroup N) (hD : GridDirichlet S hM hR ΩD) {RW : ℕ} (hR2 : 2 * S.L ≤ S.R)
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (κ₁ : ObjKind (N := N) (S := S) E₁) (κ₂ : ObjKind (N := N) (S := S) E₂) (hκ₁ : κ₁.IsBlockNorm)
    (hrr : ∀ X Y f, X ⊆ Y → κ₁.rest X (κ₁.rest Y f) = κ₁.rest X f)
    (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) {b δ D₀ : ℝ} (p : ℤ)
    (T : Cube S hM hR → Quad S N → E₁ →L[ℂ] E₂) (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (Pn : Cube S hM hR → Fine → Fine → Prop) (hPself : ∀ q y, Pn q y y)
    (hDist : ∀ q, (toDomainsDirichlet S hM hR hD).InD q → ∀ y y' : Fine, y ∈ enl q 0 → y' ∈ enl q 0 →
      Pn q y y' → S.dF y y' ≤ D₀)
    (hloc : ∀ q Φ Φ', Φ.EqOn Φ' (enl q 9) → T q Φ = T q Φ')
    (hholo : ∀ q (U : Config N (SequenceAverages.N0 S)) (v : Fsp) {W : Type} [NormedAddCommGroup W]
      [NormedSpace ℂ W] (φ : W →L[ℂ] Fsp), (∀ w, LieCQuad G (v + φ w)) →
      Admissible hD RW 𝔔 (enl q 9) (Quad.move U v) → AnalyticAt ℂ (fun w => T q (Quad.move U (v + φ w))) 0)
    (hcov : ∀ q Φ (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ), (∀ x, u x ∈ G.complexified) →
      Admissible hD RW 𝔔 (enl q 9) Φ →
      Admissible hD RW 𝔔 (enl q 9) (Φ.gauge u) → ∀ f, T q (Φ.gauge u) (κ₁.act u f) = κ₂.act u (T q Φ f))
    (hsupp : ∀ q Φ, Φ ∈ 𝔔 q 0 → (∀ f (y : Bp S), y.1 ∉ enl q 0 → κ₂.blk Φ.U (T q Φ f) y = 0) ∧
      ∀ f, T q Φ f = T q Φ (κ₁.rest (enl q 0) f))
    (ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW)
    (hω : ∀ q, (ω q).cubes = [(q.1, 0)])
    (hsup : ∀ q Φ, Φ ∈ 𝔔 q 0 → ∀ f (y : Bp S), y.1 ∈ enl q 0 →
      κ₂.blk Φ.U (T q Φ f) y ≤ b * (SequenceAverages.a0 S * (S.L : ℝ) ^ (q.1 : ℕ)) ^ p *
        sSup {t | ∃ y' : Bp S, y'.1 ∈ enl q 0 ∧ Pn q y.1 y'.1 ∧ t = κ₁.blk Φ.U f y'}) :
    IsWalkFamily G κ₁ κ₂ 𝔔 ((S.L : ℝ) ^ p.natAbs * Real.exp (δ * D₀) * b) p δ ω
      (fun _ => (S.L : ℝ) ^ p.natAbs * Real.exp (δ * D₀) * b) (fun q => T q.1) := by
  have hfl := fun ι => first_last_single (hω ι)
  have hX := fun ι => X_single (hω ι)
  have hB0 : 0 ≤ (S.L : ℝ) ^ p.natAbs * Real.exp (δ * D₀) * b := by positivity
  have h09 : ∀ q : Cube S hM hR, enl q 0 ⊆ enl q 9 := fun q => enl_mono q (by omega)
  have h04 : ∀ q : Cube S hM hR, enl q 0 ⊆ enl q 4 := fun q => enl_mono q (by omega)
  -- admissibility on `X((□)) = □̃⁹` gives the quadruple in `𝔔(□, 0)`
  have hQ : ∀ ι Φ, Admissible hD RW 𝔔 (ω ι).X Φ → Φ ∈ 𝔔 ι.1 0 := fun ι Φ hΦ =>
    hΦ ι.1 0 ι.2 (Nat.zero_le _) (by rw [hX ι])
  refine ⟨fun _ => hB0, fun ι Φ hΦ f => ?_, fun ι Φ hΦ f y hy => ?_, fun ι Φ hΦ f y hy => ?_,
    fun ι Φ Φ' h => hloc ι.1 Φ Φ' (by rw [← hX ι]; exact h),
    fun ι U v _ _ _ φ hv hΦ => hholo ι.1 U v φ hv (by rw [← hX ι]; exact hΦ),
    fun ι Φ u hu hΦ hΦ' f => hcov ι.1 Φ u hu (by rw [← hX ι]; exact hΦ) (by rw [← hX ι]; exact hΦ') f, ?_⟩
  · -- (W1) the input is read on `□̃⁴`: on `□`, and the restrictions are compatible
    rw [(hfl ι).2]
    show T ι.1 Φ f = T ι.1 Φ (κ₁.rest (enl ι.1 4) f)
    have h := (hsupp ι.1 Φ (hQ ι Φ hΦ)).2
    rw [h (κ₁.rest (enl ι.1 4) f), hrr _ _ f (h04 ι.1), ← h f]
  · -- (W1) the output vanishes off `□̃⁴`
    rw [(hfl ι).1] at hy
    exact (hsupp ι.1 Φ (hQ ι Φ hΦ)).1 f y fun h => hy (h04 ι.1 h)
  · -- (W1) the bound
    rw [(hfl ι).1] at hy
    rw [(hfl ι).2]
    have hΦQ := hQ ι Φ hΦ
    have hS0 : 0 ≤ ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl (ι.1, 0).1 ((ι.1, 0).2 + 4)),
        Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * κ₁.blk Φ.U f y' :=
      Finset.sum_nonneg fun y' _ => mul_nonneg (Real.exp_pos _).le (hκ₁.nonneg _ _ _)
    have hv0 := (zpow_pos (vectorBlockSpacing_pos S y.1) p).le
    by_cases hy0 : y.1 ∈ enl ι.1 0
    swap
    · rw [(hsupp ι.1 Φ hΦQ).1 f y hy0]
      exact mul_nonneg (mul_nonneg hB0 hv0) hS0
    set c := (S.L : ℝ) ^ p.natAbs * b * vectorBlockSpacing S y.1 ^ p
    have hc : 0 ≤ c := by positivity
    have hmain := oneCube_bound_at (M₀ := κ₁.blk Φ.U f) (hκ₁.nonneg Φ.U f)
      (P := fun y' : Bp S => y'.1 ∈ enl ι.1 0 ∧ Pn ι.1 y.1 y'.1) (dw := (ω ι).dist) (Dm := D₀) hδ
      (fun y' hy' => (dist_single_le (hω ι) (h09 ι.1 hy0) y'.1).trans
        (hDist ι.1 ι.2 y.1 y'.1 hy0 hy'.1 hy'.2)) hc (t := κ₂.blk Φ.U (T ι.1 Φ f) y) (fun M hM => by
        have hne : ∃ t, t ∈ {t | ∃ y' : Bp S, y'.1 ∈ enl ι.1 0 ∧ Pn ι.1 y.1 y'.1 ∧ t = κ₁.blk Φ.U f y'} :=
          ⟨_, y, hy0, hPself _ _, rfl⟩
        have hsS : sSup {t | ∃ y' : Bp S, y'.1 ∈ enl ι.1 0 ∧ Pn ι.1 y.1 y'.1 ∧ t = κ₁.blk Φ.U f y'} ≤ M :=
          csSup_le hne fun t ⟨y', h1, h2, ht⟩ => ht ▸ hM y' ⟨h1, h2⟩
        have hM0 : 0 ≤ M := (hκ₁.nonneg Φ.U f y).trans (hM y ⟨hy0, hPself _ _⟩)
        have haj := aj_zpow_le hD hR2 ι.2 hy0 p
        calc κ₂.blk Φ.U (T ι.1 Φ f) y
            ≤ b * (SequenceAverages.a0 S * (S.L : ℝ) ^ (ι.1.1 : ℕ)) ^ p *
                sSup {t | ∃ y' : Bp S, y'.1 ∈ enl ι.1 0 ∧ Pn ι.1 y.1 y'.1 ∧ t = κ₁.blk Φ.U f y'} :=
              hsup ι.1 Φ hΦQ f y hy0
          _ ≤ b * ((S.L : ℝ) ^ p.natAbs * vectorBlockSpacing S y.1 ^ p) * M :=
              mul_le_mul (mul_le_mul_of_nonneg_left haj hb) hsS (le_csSup_of_le
                ⟨M, fun t ⟨y', h1, h2, ht⟩ => ht ▸ hM y' ⟨h1, h2⟩⟩ ⟨y, hy0, hPself _ _, rfl⟩
                (hκ₁.nonneg _ _ _)) (by positivity)
          _ = c * M := by ring)
    have hsub : ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl ι.1 0 ∧ Pn ι.1 y.1 y'.1),
        Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * κ₁.blk Φ.U f y' ≤
        ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl (ι.1, 0).1 ((ι.1, 0).2 + 4)),
          Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * κ₁.blk Φ.U f y' :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun y' hy' => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy' ⊢
          exact h04 ι.1 hy'.1)
        fun y' _ _ => mul_nonneg (Real.exp_pos _).le (hκ₁.nonneg _ _ _)
    calc κ₂.blk Φ.U (T ι.1 Φ f) y
        ≤ Real.exp (δ * D₀) * c * ∑ y' ∈ Finset.univ.filter
            (fun y' : Bp S => y'.1 ∈ enl ι.1 0 ∧ Pn ι.1 y.1 y'.1),
            Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * κ₁.blk Φ.U f y' := by convert hmain
      _ ≤ Real.exp (δ * D₀) * c * ∑ y' ∈ Finset.univ.filter
            (fun y' : Bp S => y'.1 ∈ enl (ι.1, 0).1 ((ι.1, 0).2 + 4)),
            Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * κ₁.blk Φ.U f y' :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = _ := by ring
  · -- (W3) one index per cube
    intro q r s hs
    by_cases hne : s.Nonempty
    · obtain ⟨ι₀, hι₀⟩ := hne
      have hsub : s ⊆ {ι₀} := fun ι hι => by
        have h1 := hs ι hι
        have h2 := hs ι₀ hι₀
        rw [(hfl ι).1] at h1
        rw [(hfl ι₀).1] at h2
        exact Finset.mem_singleton.2 (Subtype.ext ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm))
      calc ∑ ι ∈ s, (S.L : ℝ) ^ p.natAbs * Real.exp (δ * D₀) * b
          ≤ ∑ ι ∈ ({ι₀} : Finset _), (S.L : ℝ) ^ p.natAbs * Real.exp (δ * D₀) * b :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hB0
        _ = _ := Finset.sum_singleton _ _
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
      exact hB0

variable (G : GaugeGroup N) (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) in
/-- **`lem:one-cube`** (core l. 10013), in the setting of `def:parameter-operators`(i), for every rate `δ₀ > 0`: for
maps `𝒯_□` with (W2) for the walk `(□)` (holomorphy along the `𝔤^c`-valued families) and, at every quadruple of
`𝔔(□, 0)`, block norms of `𝒯_□f` vanishing off `□`, `𝒯_□f` depending on `f` on `□` only (the restrictions of the input
kind being compatible), and `[𝒯_□f]_y ≤ b a_j^p sup_{y' ∈ 𝐁 ∩ □}[f]_{y'}` for `y ∈ 𝐁 ∩ □`, the `𝒯_□` with the walks
`(□)` form a family with `(L^{|p|}e^{2LM_wδ₀}b, p, δ₀/4)`; if the supremum runs only over `|y - y'|_∞ ≤ 2La_j`, with
`(L^{|p|}e^{2L²δ₀}b, p, δ₀/4)`. -/
def OneCubeStatementT : Prop :=
  28 ≤ S.L → 27 * ((20 + 2 * RW) * S.L) ≤ S.R →
  ∀ {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (κ₁ : ObjKind (N := N) (S := S) E₁) (κ₂ : ObjKind (N := N) (S := S) E₂), κ₁.IsBlockNorm →
    (∀ X Y f, X ⊆ Y → κ₁.rest X (κ₁.rest Y f) = κ₁.rest X f) →
  ∀ (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (b δ₀ : ℝ) (p : ℤ)
    (T : Cube S hM hR → Quad S N → E₁ →L[ℂ] E₂), 0 ≤ b → 0 < δ₀ →
  let aj := fun q : Cube S hM hR => SequenceAverages.a0 S * (S.L : ℝ) ^ (q.1 : ℕ)
  -- (W2) for the walk `(□)`
  (∀ q Φ Φ', Φ.EqOn Φ' (enl q 9) → T q Φ = T q Φ') →
  (∀ q (U : Config N (SequenceAverages.N0 S)) (v : Fsp) {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (φ : W →L[ℂ] Fsp), (∀ w, LieCQuad G (v + φ w)) → Admissible hD RW 𝔔 (enl q 9) (Quad.move U v) →
    AnalyticAt ℂ (fun w => T q (Quad.move U (v + φ w))) 0) →
  (∀ q Φ (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ), (∀ x, u x ∈ G.complexified) →
    Admissible hD RW 𝔔 (enl q 9) Φ →
    Admissible hD RW 𝔔 (enl q 9) (Φ.gauge u) → ∀ f, T q (Φ.gauge u) (κ₁.act u f) = κ₂.act u (T q Φ f)) →
  -- supports
  (∀ q Φ, Φ ∈ 𝔔 q 0 → (∀ f (y : Bp S), y.1 ∉ enl q 0 → κ₂.blk Φ.U (T q Φ f) y = 0) ∧
    ∀ f, T q Φ f = T q Φ (κ₁.rest (enl q 0) f)) →
  let D := {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}
  ∀ ω : D → RWalk hD RW, (∀ q, (ω q).cubes = [(q.1, 0)]) →
  -- `eq:one-cube`
  ((∀ q Φ, Φ ∈ 𝔔 q 0 → ∀ f (y : Bp S), y.1 ∈ enl q 0 →
      κ₂.blk Φ.U (T q Φ f) y ≤ b * aj q ^ p * sSup {t | ∃ y' : Bp S, y'.1 ∈ enl q 0 ∧ t = κ₁.blk Φ.U f y'}) →
    IsWalkFamily G κ₁ κ₂ 𝔔 ((S.L : ℝ) ^ p.natAbs * Real.exp (2 * S.L * (S.L : ℝ) ^ S.mM * δ₀) * b) p (δ₀ / 4) ω
      (fun _ => (S.L : ℝ) ^ p.natAbs * Real.exp (2 * S.L * (S.L : ℝ) ^ S.mM * δ₀) * b) (fun q => T q.1)) ∧
  -- the variant with the supremum over `|y - y'|_∞ ≤ 2La_j`
  ((∀ q Φ, Φ ∈ 𝔔 q 0 → ∀ f (y : Bp S), y.1 ∈ enl q 0 →
      κ₂.blk Φ.U (T q Φ f) y ≤ b * aj q ^ p * sSup {t | ∃ y' : Bp S, y'.1 ∈ enl q 0 ∧
        (Blocks.dinf y.1 y'.1 : ℝ) ≤ 2 * S.L * (S.L : ℝ) ^ (q.1 : ℕ) ∧ t = κ₁.blk Φ.U f y'}) →
    IsWalkFamily G κ₁ κ₂ 𝔔 ((S.L : ℝ) ^ p.natAbs * Real.exp (2 * (S.L : ℝ) ^ 2 * δ₀) * b) p (δ₀ / 4) ω
      (fun _ => (S.L : ℝ) ^ p.natAbs * Real.exp (2 * (S.L : ℝ) ^ 2 * δ₀) * b) (fun q => T q.1))

/-- **`lem:one-cube`.** -/
theorem one_cube (G : GaugeGroup N) (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) : OneCubeStatementT G hD RW := by
  intro hL hsep E₁ E₂ _ _ _ _ κ₁ κ₂ hκ₁ hrr 𝔔 b δ₀ p T hb hδ₀ aj hloc hholo hcov hsupp D ω hω
  have hR4 : 4 * S.L ≤ S.R := by nlinarith
  have hR2 : 2 * S.L ≤ S.R := by omega
  refine ⟨fun hsup => ?_, fun hsup => ?_⟩
  · have e : 2 * S.L * (S.L : ℝ) ^ S.mM * δ₀ = δ₀ / 4 * (8 * S.L * (S.L : ℝ) ^ S.mM) := by ring
    rw [e]
    refine one_cube_family_sup G hD hR2 κ₁ κ₂ hκ₁ hrr 𝔔 p T hb (by positivity) (fun _ _ _ => True)
      (fun _ _ => trivial) (fun q hq y y' hy hy' _ => dF_le_cube_side hD hR4 hq hy hy') hloc
      (fun q U v W _ _ φ hv h => hholo q U v φ hv h) hcov hsupp ω hω fun q Φ hΦ f y hy => ?_
    simpa only [true_and] using hsup q Φ hΦ f y hy
  · have e : 2 * (S.L : ℝ) ^ 2 * δ₀ = δ₀ / 4 * (8 * (S.L : ℝ) ^ 2) := by ring
    rw [e]
    refine one_cube_family_sup G hD hR2 κ₁ κ₂ hκ₁ hrr 𝔔 p T hb (by positivity)
      (fun q y y' => (Blocks.dinf y y' : ℝ) ≤ 2 * S.L * (S.L : ℝ) ^ (q.1 : ℕ))
      (fun q y => by
        have h0 : Blocks.dinf y y = 0 :=
          Nat.eq_zero_of_le_zero (Finset.sup_le fun σ _ => by rw [sub_self, Blocks.cd_zero])
        rw [h0, Nat.cast_zero]; positivity)
      (fun q hq y y' hy hy' h => dF_le_cube_near hD hR4 hq hy hy' h) hloc
      (fun q U v W _ _ φ hv h => hholo q U v φ hv h) hcov hsupp ω hω hsup

end WalkFamilies

end CoreLean
