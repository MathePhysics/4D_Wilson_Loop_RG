import CoreLean.BlockExtensionCut

/-! # `lem:block-extension`: the scales near the cube, regularity and admissibility of `𝐔^♭`

BALABAN_CORE.tex, l. 10273 and l. 10297–10299.

* `near_not_mem_succ2_gen`: the points within `ρs_j` of the centre of a cube of `𝒟_j` lie outside `Ω_{j+2}` if the
  separation is `R ≥ ρ + 2` (the count before `lem:walk-expansion-product`, with `27M/M_w ≥ 27(20 + 2R_W)L`); so the
  sites of `□̃^{K+1}` have scales at most `j + 1` (`not_mem_Ω2_of_enl`).
* `reg_of_cut`: a form supported where the scales are at most `j + 1`, with `a_j‖𝐁‖ ≤ b` and `a_j²‖∇_{id}𝐁‖ ≤ b'`, is
  regular with the trivial gauge field (`RegCovFieldOn`) with the constant `max(Lb, L²b')`, in the units of the scales
  of the points (core l. 10297).
* `smallWith_one`, `adm_of_cut`: the representation `𝐔^♭ = e^{ia₀𝐁}·id` with `v = id`, `A = 0` satisfies
  `eq:cube-setting` on `□̃'^9` for every cube `□' ∈ 𝒟_{j'}`, with `α = 0` and `L²b + L⁴b'` in the place of `α₁`, since the
  points of `□̃'^9` have scales at least `j' - 1` (`near_mem_prev`); so `(𝐔^♭, 0)` is admissible for `𝔔_u` if
  `L²b + L⁴b' < c_cube` (core l. 10299).
* `regWide_one`: the trivial gauge field is regular on the wide class with the constant `0`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The points within `ρs_j` of the centre of a cube of `𝒟_j` lie outside `Ω_{j+2}`** if `R ≥ ρ + 2` (the argument
of `near_not_mem_succ2`). -/
lemma near_not_mem_succ2_gen {S : SeqDom} {ρ : ℝ} (hRρ : ρ + 2 ≤ (S.R : ℝ)) {j : ℕ} {c : Tor (ellT S.L S.mT)}
    (hW : IsWalkCube S j c) {y : Tor (ellT S.L S.mT)} (hy : dist y c ≤ ρ * sM S j) : y ∉ S.Ω (j + 2) := by
  intro hy2
  obtain ⟨G, -, hGc, -, hGn⟩ := hW.cellb
  obtain ⟨z, hzG, hzn⟩ := Set.not_subset.1 hGn
  rcases Nat.lt_or_ge (j + 1) S.k with hk | hk
  · have hs := S.sep (j + 1) (by omega) hk ⟨z, hzn⟩ ⟨y, hy2⟩
    have hd := setDist_le (A := (S.Ω (j + 1))ᶜ) (B := S.Ω (j + 1 + 1)) hzn hy2
    have hzc : dist z c ≤ sM S j := Metric.mem_closedBall.1 (hGc hzG)
    have hzy : dist z y ≤ (ρ + 1) * sM S j := by
      calc dist z y ≤ dist z c + dist y c := dist_triangle_right _ _ _
        _ ≤ (ρ + 1) * sM S j := by linarith
    have hpos := sM_pos (S := S) j
    have e : ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (j + 1) = S.R * (S.L * sM S j) := by
      rw [← sM_succ]; simp only [sM]; push_cast; ring
    rw [e] at hs
    have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have h1 : (ρ + 2) * sM S j ≤ S.R * (S.L * sM S j) := by
      calc (ρ + 2) * sM S j ≤ S.R * sM S j := mul_le_mul_of_nonneg_right hRρ hpos.le
        _ ≤ S.R * (S.L * sM S j) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hpos.le hL) (Nat.cast_nonneg _)
    linarith
  · rw [S.Ω_top (j + 2) (by omega)] at hy2; exact hy2

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

include hD in
/-- **The sites of `□̃^{K+1}` have scales at most `j + 1`** if `R ≥ K + 4`. -/
lemma not_mem_Ω2_of_enl {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {K : ℕ}
    (hRK : (K : ℝ) + 4 ≤ S.R) {x : Site (SequenceAverages.N0 S)} (hx : x ∈ enl q (K + 1)) :
    S.ef x ∉ S.Ω ((q.1 : ℕ) + 2) := by
  have hx' : dist (S.ef x) (cubeC hM hR (q := q)) ≤ (((K + 1 : ℕ) : ℝ) + 1) * sM S q.1 := hx
  push_cast at hx'
  have h2 : dist (S.ef x) (cubeC hM hR (q := q)) ≤ ((K : ℝ) + 2) * sM S q.1 := by linarith
  exact near_not_mem_succ2_gen (ρ := (K : ℝ) + 2) (by linarith)
    (isWalkCube_of_InD hM hR (inD_of_inDdir S hM hR hD hq)) h2

/-- **The regularity of a cut-off form** with the trivial gauge field (core l. 10297): supported on a set `Z` whose sites
have scales at most `j + 1`, with `a_j‖𝐁‖ ≤ b` and `a_j²‖∇_{id}𝐁‖ ≤ b'` at every bond, `𝐁` satisfies
`eq:regular-complex` with the constant `max(Lb, L²b')` in the units of the scales of the points. -/
lemma reg_of_cut {E Z : Set (Site (SequenceAverages.N0 S))} {B : Form1 N (SequenceAverages.N0 S)} {j : ℕ}
    {b b' : ℝ} (hb : 0 ≤ b) (hb' : 0 ≤ b') (hZ : ∀ x ∈ Z, S.ef x ∉ S.Ω (j + 2))
    (hsupp : ∀ μ x, x ∉ Z → B μ x = 0) (hval : ∀ μ x, (S.L : ℝ) ^ j * ‖B μ x‖ ≤ b)
    (hdiff : ∀ μ ν x, ((S.L : ℝ) ^ j) ^ 2 * ‖B μ (x + unit _ ν) - B μ x‖ ≤ b') :
    RegCovFieldOn S E (1 : Config N (SequenceAverages.N0 S)) B (max (S.L * b) ((S.L : ℝ) ^ 2 * b')) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hsc : ∀ x ∈ Z, ∀ i, S.ef x ∈ S.Ω i → i ≤ j + 1 := fun x hx i hi => by
    by_contra h
    exact hZ x hx (S.Ω_anti (by omega) hi)
  have hpow : ∀ i, i ≤ j + 1 → (S.L : ℝ) ^ i ≤ S.L * (S.L : ℝ) ^ j := fun i hi => by
    calc (S.L : ℝ) ^ i ≤ (S.L : ℝ) ^ (j + 1) := pow_le_pow_right₀ hL1 hi
      _ = S.L * (S.L : ℝ) ^ j := by ring
  have hmax0 : 0 ≤ max (S.L * b) ((S.L : ℝ) ^ 2 * b') := le_max_of_le_left (by positivity)
  constructor
  · intro i μ x _ hxi _
    by_cases hB : B μ x = 0
    · rw [hB, norm_zero, mul_zero]; exact hmax0
    · have hxZ : x ∈ Z := by
        by_contra h
        exact hB (hsupp μ x h)
      have hi := hsc x hxZ i hxi
      calc (S.L : ℝ) ^ i * ‖B μ x‖ ≤ (S.L * (S.L : ℝ) ^ j) * ‖B μ x‖ :=
            mul_le_mul_of_nonneg_right (hpow i hi) (norm_nonneg _)
        _ = S.L * ((S.L : ℝ) ^ j * ‖B μ x‖) := by ring
        _ ≤ S.L * b := mul_le_mul_of_nonneg_left (hval μ x) (by positivity)
        _ ≤ _ := le_max_left _ _
  · intro i μ ν x _ _ hx hxμ _ _
    rw [show ((1 : Config N (SequenceAverages.N0 S)) μ x) = 1 from rfl, Ad_one]
    by_cases hB : B ν (x + unit _ μ) = 0 ∧ B ν x = 0
    · rw [hB.1, hB.2, sub_self, norm_zero, mul_zero]; exact hmax0
    · have hi : i ≤ j + 1 := by
        by_cases h1 : B ν x = 0
        · have h2 : B ν (x + unit _ μ) ≠ 0 := fun h2 => hB ⟨h2, h1⟩
          have hxZ : x + unit _ μ ∈ Z := by
            by_contra h
            exact h2 (hsupp ν _ h)
          exact hsc _ hxZ i hxμ
        · have hxZ : x ∈ Z := by
            by_contra h
            exact h1 (hsupp ν x h)
          exact hsc x hxZ i hx
      have hp := hpow i hi
      calc ((S.L : ℝ) ^ i) ^ 2 * ‖B ν (x + unit _ μ) - B ν x‖ ≤
            (S.L * (S.L : ℝ) ^ j) ^ 2 * ‖B ν (x + unit _ μ) - B ν x‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp 2) (norm_nonneg _)
        _ = (S.L : ℝ) ^ 2 * (((S.L : ℝ) ^ j) ^ 2 * ‖B ν (x + unit _ μ) - B ν x‖) := by ring
        _ ≤ (S.L : ℝ) ^ 2 * b' := mul_le_mul_of_nonneg_left (hdiff ν μ x) (by positivity)
        _ ≤ _ := le_max_right _ _

omit hD in
/-- `expU 0 = 1`. -/
lemma expU_zero' : expU (0 : Mat) = 1 := Units.ext (by simp [expU_val])

omit hD in
/-- `0 ∈ 𝔤`. -/
lemma zero_mem_lie (G : GaugeGroup N) : (0 : Mat) ∈ G.lie :=
  ⟨by simp, fun t => by rw [smul_zero, expU_zero']; exact G.carrier.one_mem⟩

omit hD in
/-- **The representation `e^{ia₀𝐁}·id`** with `v = id`, `A = 0`: `SmallWith` with `α = 0` and `α₁ = b₁ + b₂`, if
`a_{j'}‖𝐁‖ ≤ b₁` at the sites of `Q` and `a_{j'}²‖∇_{id}𝐁‖ ≤ b₂` at the bonds of `Q`. -/
lemma smallWith_one (G : GaugeGroup N) {Q : Set (Site (SequenceAverages.N0 S))} {j' : ℕ}
    {B : Form1 N (SequenceAverages.N0 S)} (hB : ∀ μ x, B μ x ∈ G.lieC) {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hv1 : ∀ μ x, x ∈ Q → (S.L : ℝ) ^ j' * ‖B μ x‖ ≤ b₁)
    (hv2 : ∀ ν μ' x, x ∈ Q → x + unit _ μ' ∈ Q → ((S.L : ℝ) ^ j') ^ 2 * ‖B ν (x + unit _ μ') - B ν x‖ ≤ b₂) :
    RetainedUnit.SmallWith G S j' Q (1 : Config N (SequenceAverages.N0 S)) B 0 (b₁ + b₂) := by
  refine ⟨fun _ _ => 0, fun _ => 1, fun _ => G.carrier.one_mem, fun _ _ => zero_mem_lie G, hB, ?_, ?_, ?_⟩
  · intro μ x _ _
    rw [smul_zero, expU_zero']
    show (1 : GLN) * 1 * (1 : GLN)⁻¹ = 1
    simp
  · intro μ x hx _
    refine ⟨by simp, (hv1 μ x hx).trans (by linarith)⟩
  · intro μ μ' ν x hx _ _ hxμ' _
    refine ⟨by simp, ?_⟩
    rw [show ((1 : Config N (SequenceAverages.N0 S)) μ' x) = 1 from rfl, Ad_one]
    linarith [hv1 μ x hx, hv2 ν μ' x hx hxμ']

include hD in
/-- **`(𝐔^♭, 0)` is admissible for `𝔔_u`** (core l. 10299): for `𝐁` with values in `𝔤^c`, supported on a set `Z` whose sites
have scales at most `j + 1`, with `a_j‖𝐁‖ ≤ b`, `a_j²‖∇_{id}𝐁‖ ≤ b'`, and `L²b + L⁴b' < c_cube`. -/
lemma adm_of_cut (RW : ℕ) (G : GaugeGroup N) {ccube : ℝ} {B : Form1 N (SequenceAverages.N0 S)}
    (hB : ∀ μ x, B μ x ∈ G.lieC) {j : ℕ} {Z : Set (Site (SequenceAverages.N0 S))}
    (hZ : ∀ x ∈ Z, S.ef x ∉ S.Ω (j + 2)) (hsupp : ∀ μ x, x ∉ Z → B μ x = 0) {b b' : ℝ} (hb : 0 ≤ b) (hb' : 0 ≤ b')
    (hval : ∀ μ x, (S.L : ℝ) ^ j * ‖B μ x‖ ≤ b)
    (hdiff : ∀ μ ν x, ((S.L : ℝ) ^ j) ^ 2 * ‖B μ (x + unit _ ν) - B μ x‖ ≤ b')
    (hc : (S.L : ℝ) ^ 2 * b + (S.L : ℝ) ^ 4 * b' < ccube) :
    Admissible hD RW (Qu (hM := hM) (hR := hR) G ccube) Set.univ
      (Quad.ofPair (AverageHolo.moveC (1 : Config N (SequenceAverages.N0 S)) B) 0) := by
  intro q' r hq' _ _
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  unfold Qu
  split_ifs with h0
  · -- the scales of the sites of `□̃'^9` in `Z`
    have hsc : ∀ x ∈ enl q' 9, x ∈ Z → (q'.1 : ℕ) ≤ j + 2 := by
      intro x hx hxZ
      rcases Nat.eq_zero_or_pos (q'.1 : ℕ) with h | h
      · omega
      · have hx' : dist (S.ef x) (cubeC hM hR (q := q')) ≤ 10 * sM S q'.1 := by
          have h9 : dist (S.ef x) (cubeC hM hR (q := q')) ≤ (((9 : ℕ) : ℝ) + 1) * sM S q'.1 := hx
          push_cast at h9; linarith
        have hm := near_mem_prev hR (isWalkCube_of_InD hM hR (inD_of_inDdir S hM hR hD hq')) h hx'
        by_contra hlt
        exact hZ x hxZ (S.Ω_anti (by omega) hm)
    have hpow : ∀ x ∈ enl q' 9, x ∈ Z → (S.L : ℝ) ^ (q'.1 : ℕ) ≤ (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ j := by
      intro x hx hxZ
      calc (S.L : ℝ) ^ (q'.1 : ℕ) ≤ (S.L : ℝ) ^ (j + 2) := pow_le_pow_right₀ hL1 (hsc x hx hxZ)
        _ = (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ j := by ring
    refine ⟨0, (S.L : ℝ) ^ 2 * b + (S.L : ℝ) ^ 4 * b', le_rfl, by positivity, by linarith, 1, B,
      fun μ x _ _ => rfl, smallWith_one G hB (by positivity) (by positivity) ?_ ?_⟩
    · intro μ x hx
      by_cases hBx : B μ x = 0
      · rw [hBx, norm_zero, mul_zero]; positivity
      · have hxZ : x ∈ Z := by
          by_contra h
          exact hBx (hsupp μ x h)
        calc (S.L : ℝ) ^ (q'.1 : ℕ) * ‖B μ x‖ ≤ ((S.L : ℝ) ^ 2 * (S.L : ℝ) ^ j) * ‖B μ x‖ :=
              mul_le_mul_of_nonneg_right (hpow x hx hxZ) (norm_nonneg _)
          _ = (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ j * ‖B μ x‖) := by ring
          _ ≤ (S.L : ℝ) ^ 2 * b := mul_le_mul_of_nonneg_left (hval μ x) (by positivity)
    · intro ν μ' x hx hxμ'
      by_cases hBx : B ν (x + unit _ μ') = 0 ∧ B ν x = 0
      · rw [hBx.1, hBx.2, sub_self, norm_zero, mul_zero]; positivity
      · have hp : (S.L : ℝ) ^ (q'.1 : ℕ) ≤ (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ j := by
          by_cases h1 : B ν x = 0
          · have h2 : B ν (x + unit _ μ') ≠ 0 := fun h2 => hBx ⟨h2, h1⟩
            have hxZ : x + unit _ μ' ∈ Z := by
              by_contra h
              exact h2 (hsupp ν _ h)
            exact hpow _ hxμ' hxZ
          · have hxZ : x ∈ Z := by
              by_contra h
              exact h1 (hsupp ν x h)
            exact hpow x hx hxZ
        calc ((S.L : ℝ) ^ (q'.1 : ℕ)) ^ 2 * ‖B ν (x + unit _ μ') - B ν x‖ ≤
              ((S.L : ℝ) ^ 2 * (S.L : ℝ) ^ j) ^ 2 * ‖B ν (x + unit _ μ') - B ν x‖ :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp 2) (norm_nonneg _)
          _ = (S.L : ℝ) ^ 4 * (((S.L : ℝ) ^ j) ^ 2 * ‖B ν (x + unit _ μ') - B ν x‖) := by ring
          _ ≤ (S.L : ℝ) ^ 4 * b' := mul_le_mul_of_nonneg_left (hdiff ν μ' x) (by positivity)
  · exact Set.mem_univ _

omit hD in
/-- **The trivial gauge field is regular on the wide class with the constant `0`** (core l. 10299). -/
lemma regWide_one [NeZero N] (G : GaugeGroup N) (m : ℕ) (R : Set (Site (SequenceAverages.N0 S))) :
    S.toDomSeq.RegWide G m (1 : Config N (SequenceAverages.N0 S)) 0 R := by
  intro j _ c s _ _
  refine ⟨fun _ => 1, fun _ _ => 0, fun _ _ => G.carrier.one_mem, fun μ z _ _ => ⟨zero_mem_lie G, ?_, by simp⟩,
    fun μ ν z _ _ _ _ => by simp, fun h => by simp at h⟩
  rw [smul_zero, expU_zero']
  show (1 : GLN) * 1 * (1 : GLN)⁻¹ = 1
  simp

end WalkFamilies
end CoreLean

end
