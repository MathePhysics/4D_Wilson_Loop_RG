module

public import CoreLean.WilsonLoop.Core.StepFieldTransport
public import CoreLean.LAFieldDecay
public import CoreLean.WilsonLoop.Core.DomSeqNearScales

/-!
# The field with parameters over the gauge field of a pair

`lem:step-field-pairs` (Core, `BALABAN_CORE.tex`): the bounds of the field `𝓗°` of `lem:step-field` in
the unit `a_n` of the step on a set whose sites may lie in blocks of different scales, formed with the
differences and the transports of the gauge field `U`, where `𝐔 = e^{ia₀A'}U`.

* `scaleFactor`: `T(s) = L^{2s} ω^{max{0, s-1}}`, with its bounds.
* `L_le_toDomSeq_RM`: `R M ≥ L`, by which the scales of the blocks near a site differ by at most
  one (`Blocks.DomSeq.sc_le_succ_of_dinf_le_pow`).
* `norm_gradU_le_of_yNorm`: the covariant differences of `U` at a site.
* `norm_gradU_sub_le_near`: the Hölder bound for near sites, in the unit of the block.
* `PairFieldBounds`: the three bounds `eq:step-field-pairs`.
* `fieldBounds_pairs_of_yNorm`: the three bounds from the bounds of the blocks.
* `step_field_pairs`: `lem:step-field-pairs`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal Transports LatticePaths WalkFamilies
  SmallFieldBlocks

/-! ### The factor `T(s)` -/

/-- `T(s) = L^{2s} ω^{max{0, s-1}}` (Core, the proof of `lem:step-field-pairs`). -/
def scaleFactor (L ω : ℝ) (s : ℕ) : ℝ := L ^ (2 * s) * ω ^ (s - 1)

section ScaleFactor

variable {L ω : ℝ}

theorem scaleFactor_nonneg (hL : 1 ≤ L) (hω : 0 ≤ ω) (s : ℕ) : 0 ≤ scaleFactor L ω s :=
  mul_nonneg (pow_nonneg (zero_le_one.trans hL) _) (pow_nonneg hω _)

/-- `T(s) ≤ L² (L³ω)^{max{0, s₀-1}}` for `s ≥ s₀`. -/
theorem scaleFactor_le (hL : 1 ≤ L) (hω : 0 ≤ ω) (hLω : L ^ 3 * ω ≤ 1) {s₀ s : ℕ} (hs : s₀ ≤ s) :
    scaleFactor L ω s ≤ L ^ 2 * (L ^ 3 * ω) ^ (s₀ - 1) := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hG0 : 0 ≤ L ^ 3 * ω := by positivity
  rcases s with _ | m
  · obtain rfl : s₀ = 0 := by omega
    have h1 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL
    simpa only [scaleFactor, mul_zero, pow_zero, Nat.zero_sub, mul_one] using h1
  · have e : scaleFactor L ω (m + 1) = L ^ 2 * (L ^ 2 * ω) ^ m := by
      rw [scaleFactor, Nat.add_sub_cancel, mul_pow, ← pow_mul]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (L ^ 2 * ω) ^ m ≤ (L ^ 3 * ω) ^ m := pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by norm_num)) hω) _
      _ ≤ (L ^ 3 * ω) ^ (s₀ - 1) := pow_le_pow_of_le_one hG0 hLω (by omega)

/-- `L^s T(s) ≤ L³ (L³ω)^{max{0, s₀-1}}` for `s ≥ s₀`. -/
theorem pow_mul_scaleFactor_le (hL : 1 ≤ L) (hω : 0 ≤ ω) (hLω : L ^ 3 * ω ≤ 1) {s₀ s : ℕ}
    (hs : s₀ ≤ s) : L ^ s * scaleFactor L ω s ≤ L ^ 3 * (L ^ 3 * ω) ^ (s₀ - 1) := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hG0 : 0 ≤ L ^ 3 * ω := by positivity
  rcases s with _ | m
  · obtain rfl : s₀ = 0 := by omega
    simpa [scaleFactor] using one_le_pow₀ hL
  · have e : L ^ (m + 1) * scaleFactor L ω (m + 1) = L ^ 3 * (L ^ 3 * ω) ^ m := by
      rw [scaleFactor, Nat.add_sub_cancel, mul_pow, ← pow_mul]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hG0 hLω (by omega)) (by positivity)

/-- `L^s (T(s) + T(s')) ≤ 2 L³ (L³ω)^{max{0, s₀-1}}` for `s₀ ≤ s ≤ s'`. -/
theorem pow_mul_scaleFactor_add_le (hL : 1 ≤ L) (hω : 0 ≤ ω) (hLω : L ^ 3 * ω ≤ 1) {s₀ s s' : ℕ}
    (hs : s₀ ≤ s) (hs' : s ≤ s') :
    L ^ s * (scaleFactor L ω s + scaleFactor L ω s') ≤ 2 * (L ^ 3 * (L ^ 3 * ω) ^ (s₀ - 1)) := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have h1 := pow_mul_scaleFactor_le hL hω hLω hs
  have h2 : L ^ s * scaleFactor L ω s' ≤ L ^ 3 * (L ^ 3 * ω) ^ (s₀ - 1) := by
    rcases s with _ | m
    · obtain rfl : s₀ = 0 := by omega
      have h3 := scaleFactor_le hL hω hLω (Nat.zero_le s')
      rw [pow_zero, one_mul]
      refine h3.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by norm_num)) (by positivity))
    · obtain ⟨m', rfl⟩ : ∃ m', s' = m' + 1 := ⟨s' - 1, by omega⟩
      refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans h1
      have e : ∀ m, scaleFactor L ω (m + 1) = L ^ 2 * (L ^ 2 * ω) ^ m := fun m ↦ by
        rw [scaleFactor, Nat.add_sub_cancel, mul_pow, ← pow_mul]; ring
      rw [e, e]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) ?_ (by omega)) (by positivity)
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by norm_num)) hω).trans hLω
  rw [mul_add]
  linarith only [h1, h2]

end ScaleFactor

/-! ### The bounds at the sites of one block -/

variable {N : ℕ} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-- **`R M ≥ L` for the sequence of the fine lattice of a sequence of domains**, from
`L ≤ R L^{m_M}`: the hypothesis of `Blocks.DomSeq.sc_le_succ_of_dinf_le_pow`, by which a site
within the distance `a_j` of a site in a block of the scale `j` lies in a block of a scale of at
least `j - 1` (`eq:separation`). -/
theorem L_le_toDomSeq_RM (hRM : S.L ≤ S.R * S.L ^ S.mM) : (S.toDomSeq.L : ℝ) ≤ S.toDomSeq.RM := by
  simp only [toDomSeq_L, toDomSeq_RM]
  exact_mod_cast hRM

/-- The Hölder seminorm of a block in the unit of the block is at most the norm `‖·‖_{y,β}`. -/
theorem sq_mul_yMod_le_yNorm (V : Config N (SequenceAverages.N0 S)) (β : ℝ) (H : Forms) (x : Fine) :
    vectorBlockSpacing S x ^ 2 * yMod V β H (blkPt x) ≤ yNorm V β H (blkPt x) := by
  have h1 := blk_val_nonneg H (blkPt x)
  have h2 := blk_grad_nonneg V H (blkPt x)
  have hv : vectorBlockSpacing S (blkPt x).1 = vectorBlockSpacing S x := by
    rw [vectorBlockSpacing_eq_sp, vectorBlockSpacing_eq_sp, sc_bcB]
  have h0 := (vectorBlockSpacing_pos S x).le
  unfold yNorm
  rw [hv]
  linarith only [mul_nonneg h0 h1, mul_nonneg (sq_nonneg (vectorBlockSpacing S x)) h2]

/-- **The covariant differences of `U` at a site** (Core, the proof of `lem:step-field-pairs`, "The
difference of the two covariant differences"): `a_j² ‖(∇_U H)(x)‖ ≤ 2 h_j`. -/
theorem norm_gradU_le_of_yNorm {U V : Config N (SequenceAverages.N0 S)} (A' H : Forms) {β h α : ℝ}
    {μ ν : Fin 4} {x : Fine} (hα : α ≤ 1 / 32)
    (hV : V μ x = expU (Complex.I • (((a0 S : ℝ) : ℂ) • A' μ x)) * U μ x)
    (hA : vectorBlockSpacing S x * ‖A' μ x‖ ≤ α) (hY : yNorm V β H (blkPt x) ≤ h) :
    vectorBlockSpacing S x ^ 2 * ‖Dfw (PairConcrete.aC S) U μ (H ν) x‖ ≤ 2 * h := by
  have hη := a0_pos S
  have hv := vectorBlockSpacing_pos S x
  have hLpos := S.Lpos
  have hηv : a0 S ≤ vectorBlockSpacing S x := by
    unfold vectorBlockSpacing
    exact le_mul_of_one_le_right hη.le (one_le_pow₀ (by exact_mod_cast hLpos))
  obtain ⟨h1, h2⟩ := site_le_yNorm V β H x
  have hH : vectorBlockSpacing S x * ‖H ν x‖ ≤ h :=
    ((mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i ↦ H i x) ν) hv.le).trans h1).trans hY
  have hf : vectorBlockSpacing S x ^ 2 * ‖Dfw (PairConcrete.aC S) V μ (H ν) x‖ ≤ h :=
    ((mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i : Fin 4 × Fin 4 ↦
      Dfw (PairConcrete.aC S) V i.1 (H i.2) x) (μ, ν)) (by positivity)).trans h2).trans hY
  set f : Mat := Dfw (PairConcrete.aC S) V μ (H ν) x with hfdef
  set W : Mat := H ν x + ((a0 S : ℝ) : ℂ) • f with hW
  have hWn : vectorBlockSpacing S x * ‖W‖ ≤ 2 * h := by
    have h3 : ‖W‖ ≤ ‖H ν x‖ + a0 S * ‖f‖ := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
    have h4 : vectorBlockSpacing S x * (a0 S * ‖f‖) ≤ vectorBlockSpacing S x ^ 2 * ‖f‖ := by
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hηv (norm_nonneg _)) hv.le
    linarith only [mul_le_mul_of_nonneg_left h3 hv.le, h4, hH, hf]
  have hαη : a0 S * ‖-A' μ x‖ ≤ 1 / 32 := by
    rw [norm_neg]
    exact (mul_le_mul_of_nonneg_right hηv (norm_nonneg _)).trans (hA.trans hα)
  have e : Dfw (PairConcrete.aC S) U μ (H ν) x - f =
      (((a0 S : ℝ) : ℂ)⁻¹) • (Ad (expU (Complex.I • (((a0 S : ℝ) : ℂ) • (-A' μ x)))) W - W) :=
    dfw_sub_dfw_moved A' H hη μ ν x hV
  have h5 := norm_E_le hη (-A' μ x) W hαη
  rw [← e, norm_neg] at h5
  have h6 := norm_le_norm_add_norm_sub' (Dfw (PairConcrete.aC S) U μ (H ν) x) f
  have h7 : vectorBlockSpacing S x ^ 2 * (6 * ‖A' μ x‖ * ‖W‖) ≤ 6 * (1 / 32 * (2 * h)) := by
    calc _ = 6 * ((vectorBlockSpacing S x * ‖A' μ x‖) * (vectorBlockSpacing S x * ‖W‖)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (hA.trans hα) hWn (by positivity)
          (by norm_num)) (by norm_num)
  have h8 : 0 ≤ h := (by positivity : (0 : ℝ) ≤ vectorBlockSpacing S x * ‖H ν x‖).trans hH
  have h9 := mul_le_mul_of_nonneg_left (h6.trans (add_le_add le_rfl h5)) (sq_nonneg (vectorBlockSpacing S x))
  linarith only [h7, h8, h9, hf]

/-- **The Hölder bound for near sites** (Core, the proof of `lem:step-field-pairs`), in the unit `a_j`
of the block of `x`: for `|x - x'|₁ ≤ ½(a_j - a₀)`,
`a_j² ‖Ad_{U(γ)}(∇_U H)(x') - (∇_U H)(x)‖ ≤ 10 h_j (|x - x'|₁/a_j)^β`. -/
theorem norm_gradU_sub_le_near (hL : 11 ≤ S.L) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {U V : Config N (SequenceAverages.N0 S)} (hU : U.IsGaugeField) (A' H : Forms) {X : Set Fine}
    {β h α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hα0 : 0 ≤ α) (hα : 6 * (S.L : ℝ) ^ 3 * α ≤ 1)
    (hV : ∀ μ y, y ∈ X → y + unit _ μ ∈ X →
      V μ y = expU (Complex.I • (((a0 S : ℝ) : ℂ) • A' μ y)) * U μ y)
    (hA1 : ∀ μ y, y ∈ X → y + unit _ μ ∈ X → vectorBlockSpacing S y * ‖A' μ y‖ ≤ α)
    (hA2 : ∀ μ κ y, y ∈ X → y + unit _ κ ∈ X → y + unit _ μ ∈ X → y + unit _ κ + unit _ μ ∈ X →
      vectorBlockSpacing S y ^ 2 * ‖Dfw (PairConcrete.aC S) U κ (A' μ) y‖ ≤ α)
    {μ ν : Fin 4} {x x' : Fine} {γ : List (Bond (SequenceAverages.N0 S))}
    (hx : x ∈ X) (hxe : x + unit _ μ ∈ X) (hne : x ≠ x') (hγ : IsShortest x x' γ)
    (hd : Blocks.d1 x x' ≤ Blocks.half S.L (S.toDomSeq.sc x))
    (hγX : ∀ b ∈ γ, b.site ∈ X ∧ b.plus ∈ X ∧ b.site + unit _ μ ∈ X ∧ b.plus + unit _ μ ∈ X)
    (hY : yNorm V β H (blkPt x) ≤ h) :
    vectorBlockSpacing S x ^ 2 * ‖Ad (U.hol γ) (Dfw (PairConcrete.aC S) U μ (H ν) x') -
      Dfw (PairConcrete.aC S) U μ (H ν) x‖ ≤
        10 * h * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc x) ^ β := by
  have hη := a0_pos S
  have hv := vectorBlockSpacing_pos S x
  have hLpos := S.Lpos
  have hL11 : (11 : ℝ) ≤ S.L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ S.L := by linarith only [hL11]
  set j := S.toDomSeq.sc x with hj
  have hva : vectorBlockSpacing S x = a0 S * (S.L : ℝ) ^ j := rfl
  have hηv : a0 S ≤ vectorBlockSpacing S x := by
    rw [hva]; exact le_mul_of_one_le_right hη.le (one_le_pow₀ hL1)
  have hhalf : 2 * Blocks.half S.L j + 1 = S.L ^ j := Blocks.two_half_add_one S.L_odd j
  have hγne : γ ≠ [] := by
    rintro rfl
    exact hne hγ.2.1
  have hdpos : 1 ≤ Blocks.d1 x x' := by rw [← hγ.2.2]; exact List.length_pos_iff.2 hγne
  obtain ⟨h1, h2⟩ := site_le_yNorm V β H x
  have hH : ∀ ν, vectorBlockSpacing S x * ‖H ν x‖ ≤ h := fun ν ↦
    ((mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i ↦ H i x) ν) hv.le).trans h1).trans hY
  have hf : ∀ κ ν, vectorBlockSpacing S x ^ 2 * ‖Dfw (PairConcrete.aC S) V κ (H ν) x‖ ≤ h := fun κ ν ↦
    ((mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i : Fin 4 × Fin 4 ↦
      Dfw (PairConcrete.aC S) V i.1 (H i.2) x) (κ, ν)) (by positivity)).trans h2).trans hY
  have hh : 0 ≤ h := (yNorm_nonneg V β H (blkPt x)).trans hY
  -- the sites near `x` and their scales
  set X' : Set Fine := {z | z ∈ X ∧ Blocks.d1 x z ≤ S.L ^ j} with hX'
  have hscale : ∀ z ∈ X', vectorBlockSpacing S x ≤ S.L * vectorBlockSpacing S z := fun z hz ↦ by
    have h3 : j ≤ S.toDomSeq.sc z + 1 :=
      S.toDomSeq.sc_le_succ_of_dinf_le_pow (L_le_toDomSeq_RM hRM) (by
        rw [Blocks.dinf_comm]; exact (Blocks.dinf_le_d1 _ _).trans hz.2)
    calc vectorBlockSpacing S x = a0 S * (S.L : ℝ) ^ j := rfl
      _ ≤ a0 S * (S.L : ℝ) ^ (S.toDomSeq.sc z + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 h3) hη.le
      _ = _ := by unfold vectorBlockSpacing; ring
  have hstep : ∀ (z : Fine) (κ : Fin 4), Blocks.d1 z (z + unit _ κ) ≤ 1 := fun z κ ↦ by
    have := d1_pend_le (s := z) (γ := [⟨z, κ, true⟩]) ⟨rfl, trivial⟩
    simpa [pend, Bond.plus] using this
  have hpts : ∀ b ∈ γ, Blocks.d1 x b.site ≤ Blocks.d1 x x' ∧ Blocks.d1 x b.plus ≤ Blocks.d1 x x' :=
    fun b hb ↦ by
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hb
      have hP := isPath_append.1 hγ.1
      have hlen := hγ.2.2
      simp only [List.length_append, List.length_cons] at hlen
      have h3 := d1_pend_le hP.1
      have h4 := d1_pend_le (s := x) (γ := l₁ ++ [b]) (isPath_append.2 ⟨hP.1, hP.2.1, trivial⟩)
      rw [pend_append] at h4
      simp only [pend, List.length_append, List.length_singleton] at h4
      rw [← hP.2.1] at h3
      omega
  have hnear : ∀ z, Blocks.d1 x z ≤ Blocks.d1 x x' → ∀ κ, Blocks.d1 x (z + unit _ κ) ≤ S.L ^ j :=
    fun z hz κ ↦ by
      have h3 := d1_triangle x z (z + unit _ κ)
      have h4 := hstep z κ
      omega
  have hnear' : ∀ z, Blocks.d1 x z ≤ Blocks.d1 x x' → Blocks.d1 x z ≤ S.L ^ j := fun z hz ↦ by omega
  have hγX' : ∀ b ∈ γ, b.site ∈ X' ∧ b.plus ∈ X' ∧ b.site + unit _ μ ∈ X' ∧ b.plus + unit _ μ ∈ X' :=
    fun b hb ↦ by
      obtain ⟨g1, g2, g3, g4⟩ := hγX b hb
      obtain ⟨d1, d2⟩ := hpts b hb
      exact ⟨⟨g1, hnear' _ d1⟩, ⟨g2, hnear' _ d2⟩, ⟨g3, hnear _ d1 μ⟩, ⟨g4, hnear _ d2 μ⟩⟩
  have hd0 : Blocks.d1 x x = 0 := d1_self x
  have hxX' : x ∈ X' := ⟨hx, by rw [hd0]; exact Nat.zero_le _⟩
  have hxeX' : x + unit _ μ ∈ X' := ⟨hxe, hnear x (by rw [hd0]; exact Nat.zero_le _) μ⟩
  -- the numbers `Lα` and `L²α`
  have hα₁ : (S.L : ℝ) * α ≤ 1 / 100 := by
    have h3 : (121 : ℝ) * (S.L * α) ≤ (S.L : ℝ) ^ 2 * (S.L * α) :=
      mul_le_mul_of_nonneg_right (by linarith only [pow_le_pow_left₀ (by norm_num) hL11 2]) (by positivity)
    linarith only [h3, hα, show (S.L : ℝ) ^ 2 * (S.L * α) = S.L ^ 3 * α by ring]
  have hα₂ : (S.L : ℝ) ^ 2 * α ≤ 1 / 50 := by
    have h3 : (11 : ℝ) * (S.L ^ 2 * α) ≤ (S.L : ℝ) * (S.L ^ 2 * α) :=
      mul_le_mul_of_nonneg_right hL11 (by positivity)
    linarith only [h3, hα, show (S.L : ℝ) * (S.L ^ 2 * α) = S.L ^ 3 * α by ring]
  have hratio : ∀ m : ℕ, a0 S * m / vectorBlockSpacing S x = (m : ℝ) / (S.L : ℝ) ^ j := fun m ↦ by
    rw [hva]; field_simp
  have hd' : (γ.length : ℝ) = Blocks.d1 x x' := by exact_mod_cast hγ.2.2
  have key := norm_gradU_sub_le_of_moved (β := β) (α₁ := S.L * α) (α₂ := S.L ^ 2 * α) (μ := μ) (ν := ν)
    (x := x) (γ := γ) hU A' H (X := X') (fun μ y h3 h4 ↦ hV μ y h3.1 h4.1) hη hηv hh hβ0 hβ1
    (by positivity) hα₁ (by positivity) hα₂
    (fun μ y h3 h4 ↦ by
      have h5 := hA1 μ y h3.1 h4.1
      calc _ ≤ (S.L * vectorBlockSpacing S y) * ‖A' μ y‖ :=
            mul_le_mul_of_nonneg_right (hscale y h3) (norm_nonneg _)
        _ = S.L * (vectorBlockSpacing S y * ‖A' μ y‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity))
    (fun μ κ y h3 h4 h5 h6 ↦ by
      have h7 := hA2 μ κ y h3.1 h4.1 h5.1 h6.1
      calc _ ≤ (S.L * vectorBlockSpacing S y) ^ 2 * ‖Dfw (PairConcrete.aC S) U κ (A' μ) y‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv.le (hscale y h3) 2) (norm_nonneg _)
        _ = S.L ^ 2 * (vectorBlockSpacing S y ^ 2 * ‖Dfw (PairConcrete.aC S) U κ (A' μ) y‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity))
    hγ.1 hγne (by
      have h3 : (2 : ℝ) * γ.length ≤ (S.L : ℝ) ^ j := by
        rw [hγ.2.2]; exact_mod_cast (by omega : 2 * Blocks.d1 x x' ≤ S.L ^ j)
      rw [hva]
      linarith only [mul_le_mul_of_nonneg_left h3 hη.le])
    hxX' hxeX' hγX' hH hf (fun κ ν k hk ↦ by
      rw [hratio]
      have hs := (shortest_split hγ k).1
      have hlen : (γ.take k).length = k := by rw [List.length_take]; exact min_eq_left hk
      have hkd : k ≤ Blocks.half S.L j := by rw [hγ.2.2] at hk; omega
      by_cases hz : x = pend x (γ.take k)
      · have hk0 : k = 0 := by rw [← hlen, hs.2.2, ← hz, hd0]
        subst hk0
        simp only [List.take_zero, pend, Config.hol, List.map_nil, List.prod_nil, Ad_one, sub_self,
          norm_zero, mul_zero]
        exact mul_nonneg hh (Real.rpow_nonneg (by positivity) _)
      · have hsc : S.toDomSeq.sc (bc S.toDomSeq x) = j := sc_bc S.toDomSeq x
        have hdk : Blocks.d1 x (pend x (γ.take k)) = k := by rw [← hs.2.2, hlen]
        have hp := piece_le V (β := β) H (κ, ν) hs hz (by rw [hsc, hdk]; omega) (by rw [hsc, hdk]; omega)
        rw [hsc, hdk] at hp
        have h3 := (sq_mul_yMod_le_yNorm V β H x).trans hY
        have hr : 0 ≤ ((k : ℝ) / (S.L : ℝ) ^ j) ^ β := Real.rpow_nonneg (by positivity) _
        calc _ ≤ vectorBlockSpacing S x ^ 2 * (((k : ℝ) / (S.L : ℝ) ^ j) ^ β * yMod V β H (blkPt x)) :=
              mul_le_mul_of_nonneg_left hp (by positivity)
          _ = ((k : ℝ) / (S.L : ℝ) ^ j) ^ β * (vectorBlockSpacing S x ^ 2 * yMod V β H (blkPt x)) := by ring
          _ ≤ ((k : ℝ) / (S.L : ℝ) ^ j) ^ β * h := mul_le_mul_of_nonneg_left h3 hr
          _ = _ := mul_comm _ _)
  rw [hratio, hd', hγ.2.1] at key
  exact key

/-- The reverse of a shortest path. -/
theorem isShortest_reverse {n : ℕ} [NeZero n] {x x' : Site n} {γ : List (Bond n)}
    (hγ : IsShortest x x' γ) : IsShortest x' x (γ.map Bond.rev).reverse := by
  have key : ∀ (γ : List (Bond n)) (x : Site n), IsPath x γ →
      IsPath (pend x γ) (γ.map Bond.rev).reverse ∧ pend (pend x γ) (γ.map Bond.rev).reverse = x := by
    intro γ
    induction γ with
    | nil => intro x _; exact ⟨trivial, rfl⟩
    | cons b γ ih =>
      intro x hP
      obtain ⟨h1, h2⟩ := ih b.plus hP.2
      simp only [List.map_cons, List.reverse_cons, pend]
      refine ⟨isPath_append.2 ⟨h1, ?_⟩, ?_⟩
      · rw [h2]; exact ⟨Bond.rev_site b, trivial⟩
      · rw [pend_append, h2]
        simp only [pend]
        rw [Bond.rev_plus]; exact hP.1
  obtain ⟨h1, h2⟩ := key γ x hγ.1
  rw [hγ.2.1] at h1 h2
  exact ⟨h1, h2, by rw [List.length_reverse, List.length_map, hγ.2.2, d1_comm]⟩

/-- **The three bounds `eq:step-field-pairs`** of a form `H` on a set `X` in the unit `a_n`, with the
number `η` and with the differences and the transports of the gauge field `U`; the pairs and the paths
are those of `def:local-divergence-form` on `X`. -/
structure PairFieldBounds (U : Config N (SequenceAverages.N0 S)) (β η : ℝ) (X : Set Fine) (n : ℕ)
    (H : Forms) : Prop where
  /-- `a_n ‖H‖ ≤ (1/5) L² η`. -/
  form : ∀ μ, ∀ x ∈ X, sp S.L S.k n * ‖H μ x‖ ≤ 1 / 5 * S.L ^ 2 * η
  /-- `a_n² ‖∇_U H‖ ≤ (2/5) L² η`. -/
  grad : ∀ μ ν x, x ∈ X → x + unit _ μ ∈ X →
    sp S.L S.k n ^ 2 * ‖Dfw (PairConcrete.aC S) U μ (H ν) x‖ ≤ 2 / 5 * S.L ^ 2 * η
  /-- `a_n² ‖Ad_{U(γ)}(∇_U H)(x') - (∇_U H)(x)‖ ≤ 2 L³ η (|x - x'|₁/a_n)^β`. -/
  holder : ∀ μ ν x x' (γ : List (Bond (SequenceAverages.N0 S))), x ∈ X → x' ∈ X →
    x + unit _ μ ∈ X → x' + unit _ μ ∈ X → x ≠ x' → Blocks.d1 x x' ≤ S.L ^ n → IsShortest x x' γ →
    (∀ b ∈ γ, b.site ∈ X ∧ b.plus ∈ X ∧ b.site + unit _ μ ∈ X ∧ b.plus + unit _ μ ∈ X) →
    sp S.L S.k n ^ 2 * ‖Ad (U.hol γ) (Dfw (PairConcrete.aC S) U μ (H ν) x') -
      Dfw (PairConcrete.aC S) U μ (H ν) x‖ ≤
        2 * S.L ^ 3 * η * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ n) ^ β

/-- **The bounds in the unit `a_n` of the step on a set with blocks of several scales** (Core, the
proof of `lem:step-field-pairs`): the block bound `eq:step-field-block` of a form `H` over
`𝐔 = e^{ia₀A'}U`, with the scales of the blocks at most `i ≤ n`, gives the three bounds
`eq:step-field-pairs` formed with the differences and the transports of `U`, with the further factor
`(L³ω)^{max{0, n-i-1}}`. -/
theorem fieldBounds_pairs_of_yNorm (hL : 11 ≤ S.L) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {U V : Config N (SequenceAverages.N0 S)} (hU : U.IsGaugeField) (A' H : Forms) {X : Set Fine}
    {n i : ℕ} (hin : i ≤ n) {β η₀ ω α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hη₀ : 0 ≤ η₀) (hω : 0 ≤ ω)
    (hLω : (S.L : ℝ) ^ 3 * ω ≤ 1) (hα0 : 0 ≤ α) (hα : 6 * (S.L : ℝ) ^ 3 * α ≤ 1)
    (hsc : ∀ x ∈ X, S.toDomSeq.sc x ≤ i)
    (hV : ∀ μ y, y ∈ X → y + unit _ μ ∈ X →
      V μ y = expU (Complex.I • (((a0 S : ℝ) : ℂ) • A' μ y)) * U μ y)
    (hA1 : ∀ μ y, y ∈ X → y + unit _ μ ∈ X → vectorBlockSpacing S y * ‖A' μ y‖ ≤ α)
    (hA2 : ∀ μ κ y, y ∈ X → y + unit _ κ ∈ X → y + unit _ μ ∈ X → y + unit _ κ + unit _ μ ∈ X →
      vectorBlockSpacing S y ^ 2 * ‖Dfw (PairConcrete.aC S) U κ (A' μ) y‖ ≤ α)
    (hY : ∀ x ∈ X, yNorm V β H (blkPt x) ≤ 1 / 5 * η₀ * ω ^ (n - S.toDomSeq.sc x - 1)) :
    PairFieldBounds U β (η₀ * (S.L ^ 3 * ω) ^ (n - i - 1)) X n H := by
  have hLpos := S.Lpos
  have hL11 : (11 : ℝ) ≤ S.L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ S.L := by linarith only [hL11]
  have hspn := Lattices.sp_pos (k := S.k) hLpos n
  set F : ℝ := (S.L ^ 3 * ω) ^ (n - i - 1) with hF
  have hF0 : 0 ≤ F := by positivity
  have hα32 : α ≤ 1 / 32 := by
    have h3 : (1331 : ℝ) * α ≤ (S.L : ℝ) ^ 3 * α :=
      mul_le_mul_of_nonneg_right (by linarith only [pow_le_pow_left₀ (by norm_num) hL11 3]) hα0
    linarith only [h3, hα]
  -- the unit `a_n` against the unit of a block
  have hunit : ∀ x ∈ X, sp S.L S.k n =
      (S.L : ℝ) ^ (n - S.toDomSeq.sc x) * vectorBlockSpacing S x := fun x hx ↦ by
    rw [vectorBlockSpacing_eq_sp]
    unfold sp
    rw [← mul_assoc, ← pow_add]
    congr 2
    have := hsc x hx
    omega
  have hT : ∀ x ∈ X, ∀ (c B : ℝ), vectorBlockSpacing S x ^ 2 * B ≤
      c * (1 / 5 * η₀ * ω ^ (n - S.toDomSeq.sc x - 1)) →
      sp S.L S.k n ^ 2 * B ≤ c * (1 / 5 * η₀ * scaleFactor S.L ω (n - S.toDomSeq.sc x)) :=
    fun x hx c B hB ↦ by
      rw [hunit x hx, scaleFactor]
      calc _ = (S.L : ℝ) ^ (2 * (n - S.toDomSeq.sc x)) * (vectorBlockSpacing S x ^ 2 * B) := by ring
        _ ≤ (S.L : ℝ) ^ (2 * (n - S.toDomSeq.sc x)) *
            (c * (1 / 5 * η₀ * ω ^ (n - S.toDomSeq.sc x - 1))) :=
              mul_le_mul_of_nonneg_left hB (by positivity)
        _ = _ := by ring
  have hgrad : ∀ μ ν x, x ∈ X → x + unit _ μ ∈ X →
      sp S.L S.k n ^ 2 * ‖Dfw (PairConcrete.aC S) U μ (H ν) x‖ ≤
        2 * (1 / 5 * η₀ * scaleFactor S.L ω (n - S.toDomSeq.sc x)) := fun μ ν x hx hxe ↦
    hT x hx 2 _ (norm_gradU_le_of_yNorm A' H hα32 (hV μ x hx hxe) (hA1 μ x hx hxe) (hY x hx))
  refine ⟨fun μ x hx ↦ ?_, fun μ ν x hx hxe ↦ ?_, ?_⟩
  · -- the form
    have h1 := (site_le_yNorm V β H x).1
    have hv := vectorBlockSpacing_pos S x
    have h2 : vectorBlockSpacing S x * ‖H μ x‖ ≤ 1 / 5 * η₀ * ω ^ (n - S.toDomSeq.sc x - 1) :=
      ((mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i ↦ H i x) μ) hv.le).trans h1).trans (hY x hx)
    have h3 := scaleFactor_le hL1 hω hLω (Nat.sub_le_sub_left (hsc x hx) n)
    have h4 : (S.L : ℝ) ^ (n - S.toDomSeq.sc x) ≤ (S.L : ℝ) ^ (2 * (n - S.toDomSeq.sc x)) :=
      pow_le_pow_right₀ hL1 (by omega)
    calc sp S.L S.k n * ‖H μ x‖ =
          (S.L : ℝ) ^ (n - S.toDomSeq.sc x) * (vectorBlockSpacing S x * ‖H μ x‖) := by
            rw [hunit x hx, mul_assoc]
      _ ≤ (S.L : ℝ) ^ (2 * (n - S.toDomSeq.sc x)) *
          (1 / 5 * η₀ * ω ^ (n - S.toDomSeq.sc x - 1)) :=
            mul_le_mul h4 h2 (by positivity) (by positivity)
      _ = 1 / 5 * η₀ * scaleFactor S.L ω (n - S.toDomSeq.sc x) := by rw [scaleFactor]; ring
      _ ≤ 1 / 5 * η₀ * (S.L ^ 2 * F) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  · -- the covariant differences
    have h3 := scaleFactor_le hL1 hω hLω (Nat.sub_le_sub_left (hsc x hx) n)
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 / 5 * η₀ by positivity)
    linarith only [hgrad μ ν x hx hxe, h4]
  · -- the Hölder bound, first for `x` in the block of the larger scale
    have key : ∀ μ ν x x' (γ : List (Bond (SequenceAverages.N0 S))), x ∈ X → x' ∈ X →
        x + unit _ μ ∈ X → x' + unit _ μ ∈ X → x ≠ x' → Blocks.d1 x x' ≤ S.L ^ n →
        IsShortest x x' γ →
        (∀ b ∈ γ, b.site ∈ X ∧ b.plus ∈ X ∧ b.site + unit _ μ ∈ X ∧ b.plus + unit _ μ ∈ X) →
        S.toDomSeq.sc x' ≤ S.toDomSeq.sc x →
        sp S.L S.k n ^ 2 * ‖Ad (U.hol γ) (Dfw (PairConcrete.aC S) U μ (H ν) x') -
          Dfw (PairConcrete.aC S) U μ (H ν) x‖ ≤
            2 * S.L ^ 3 * (η₀ * F) * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ n) ^ β := by
      intro μ ν x x' γ hx hx' hxe hxe' hne hdn hγ hγX hss
      set j := S.toDomSeq.sc x with hj
      set d := Blocks.d1 x x' with hd
      have hjn : j ≤ n := (hsc x hx).trans hin
      have hhalf : 2 * Blocks.half S.L j + 1 = S.L ^ j := Blocks.two_half_add_one S.L_odd j
      have hLs : (S.L : ℝ) ^ n = (S.L : ℝ) ^ (n - j) * (S.L : ℝ) ^ j := by
        rw [← pow_add]; congr 1; omega
      have hs1 : (1 : ℝ) ≤ (S.L : ℝ) ^ (n - j) := one_le_pow₀ hL1
      have hjpos : (0 : ℝ) < (S.L : ℝ) ^ j := by positivity
      have hspos : (0 : ℝ) < (S.L : ℝ) ^ (n - j) := by positivity
      have hq : (d : ℝ) / (S.L : ℝ) ^ j = (S.L : ℝ) ^ (n - j) * ((d : ℝ) / (S.L : ℝ) ^ n) := by
        rw [hLs]; field_simp
      have hpow : ∀ q : ℝ, 0 ≤ q → ((S.L : ℝ) ^ (n - j) * q) ^ β ≤ (S.L : ℝ) ^ (n - j) * q ^ β :=
        fun q hq0 ↦ by
          rw [Real.mul_rpow hspos.le hq0]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hs1 hβ1) (Real.rpow_nonneg hq0 _)
      have hr0 : 0 ≤ ((d : ℝ) / (S.L : ℝ) ^ n) ^ β := Real.rpow_nonneg (by positivity) _
      by_cases hnear : d ≤ Blocks.half S.L j
      · -- near sites
        have h1 := norm_gradU_sub_le_near (ν := ν) hL hRM hU A' H hβ0 hβ1 hα0 hα hV hA1 hA2 hx hxe hne
          hγ hnear hγX (hY x hx)
        have h2 := hT x hx (10 * ((d : ℝ) / (S.L : ℝ) ^ j) ^ β) _ (h1.trans_eq (by ring))
        have h3 := hpow ((d : ℝ) / (S.L : ℝ) ^ n) (by positivity)
        rw [← hq] at h3
        have h4 := pow_mul_scaleFactor_le hL1 hω hLω (Nat.sub_le_sub_left (hsc x hx) n)
        have hT0 := scaleFactor_nonneg hL1 hω (n - j)
        calc _ ≤ 10 * ((d : ℝ) / (S.L : ℝ) ^ j) ^ β * (1 / 5 * η₀ * scaleFactor S.L ω (n - j)) := h2
          _ = 2 * η₀ * scaleFactor S.L ω (n - j) * ((d : ℝ) / (S.L : ℝ) ^ j) ^ β := by ring
          _ ≤ 2 * η₀ * scaleFactor S.L ω (n - j) *
              ((S.L : ℝ) ^ (n - j) * ((d : ℝ) / (S.L : ℝ) ^ n) ^ β) :=
                mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = 2 * η₀ * ((d : ℝ) / (S.L : ℝ) ^ n) ^ β *
              ((S.L : ℝ) ^ (n - j) * scaleFactor S.L ω (n - j)) := by ring
          _ ≤ 2 * η₀ * ((d : ℝ) / (S.L : ℝ) ^ n) ^ β * (S.L ^ 3 * F) :=
                mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = _ := by ring
      · -- distant sites
        have hd49 : 4 / 9 * (S.L : ℝ) ^ j ≤ d := by
          have hd1 : 1 ≤ d := by omega
          have h1 : (4 * S.L ^ j : ℕ) ≤ 9 * d := by
            rcases Nat.eq_zero_or_pos j with h0 | h0
            · rw [h0, pow_zero]; omega
            · have h9 : 9 ≤ S.L ^ j :=
                (by omega : 9 ≤ S.L).trans (Nat.le_self_pow h0.ne' _)
              omega
          have h2 : (4 : ℝ) * (S.L : ℝ) ^ j ≤ 9 * d := by exact_mod_cast h1
          linarith only [h2]
        have h1 : 1 ≤ 9 / 4 * ((S.L : ℝ) ^ (n - j) * ((d : ℝ) / (S.L : ℝ) ^ n) ^ β) := by
          have h2 : (4 / 9 : ℝ) ≤ (d : ℝ) / (S.L : ℝ) ^ j := by rw [le_div_iff₀ hjpos]; exact hd49
          have h3 : (4 / 9 : ℝ) ≤ (4 / 9 : ℝ) ^ β :=
            Real.self_le_rpow_of_le_one (by norm_num) (by norm_num) hβ1
          have h4 := Real.rpow_le_rpow (by norm_num) h2 hβ0
          have h5 := hpow ((d : ℝ) / (S.L : ℝ) ^ n) (by positivity)
          rw [← hq] at h5
          linarith only [h3, h4, h5]
        have h2 : ‖Ad (U.hol γ) (Dfw (PairConcrete.aC S) U μ (H ν) x') -
            Dfw (PairConcrete.aC S) U μ (H ν) x‖ ≤ ‖Dfw (PairConcrete.aC S) U μ (H ν) x'‖ +
              ‖Dfw (PairConcrete.aC S) U μ (H ν) x‖ := by
          refine (norm_sub_le _ _).trans_eq ?_
          rw [SupportCont.opNorm_Ad_unitary (hol_isU hU γ)]
        have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (sp S.L S.k n))
        have h4 := hgrad μ ν x hx hxe
        have h5 := hgrad μ ν x' hx' hxe'
        have h6 := pow_mul_scaleFactor_add_le hL1 hω hLω (Nat.sub_le_sub_left (hsc x hx) n)
          (Nat.sub_le_sub_left hss n)
        have hT0 := scaleFactor_nonneg hL1 hω (n - j)
        have hT1 := scaleFactor_nonneg hL1 hω (n - S.toDomSeq.sc x')
        set Ts := scaleFactor S.L ω (n - j) + scaleFactor S.L ω (n - S.toDomSeq.sc x') with hTs
        have hTs0 : 0 ≤ Ts := add_nonneg hT0 hT1
        have h7 : sp S.L S.k n ^ 2 * ‖Ad (U.hol γ) (Dfw (PairConcrete.aC S) U μ (H ν) x') -
            Dfw (PairConcrete.aC S) U μ (H ν) x‖ ≤ 2 / 5 * η₀ * Ts := by
          rw [hTs]; linarith only [h3, h4, h5]
        calc _ ≤ 2 / 5 * η₀ * Ts * 1 := by rw [mul_one]; exact h7
          _ ≤ 2 / 5 * η₀ * Ts * (9 / 4 * ((S.L : ℝ) ^ (n - j) * ((d : ℝ) / (S.L : ℝ) ^ n) ^ β)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 9 / 10 * η₀ * ((d : ℝ) / (S.L : ℝ) ^ n) ^ β * ((S.L : ℝ) ^ (n - j) * Ts) := by ring
          _ ≤ 9 / 10 * η₀ * ((d : ℝ) / (S.L : ℝ) ^ n) ^ β * (2 * (S.L ^ 3 * F)) :=
              mul_le_mul_of_nonneg_left h6 (by positivity)
          _ ≤ _ := by
              have : 0 ≤ S.L ^ 3 * η₀ * F * ((d : ℝ) / (S.L : ℝ) ^ n) ^ β := by positivity
              linarith only [this]
    intro μ ν x x' γ hx hx' hxe hxe' hne hdn hγ hγX
    rcases le_total (S.toDomSeq.sc x') (S.toDomSeq.sc x) with hss | hss
    · exact key μ ν x x' γ hx hx' hxe hxe' hne hdn hγ hγX hss
    · have h1 := key μ ν x' x _ hx' hx hxe' hxe hne.symm (by rwa [d1_comm]) (isShortest_reverse hγ)
        (fun b hb ↦ by
          obtain ⟨b', hb', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hb)
          obtain ⟨g1, g2, g3, g4⟩ := hγX b' hb'
          rw [Bond.rev_plus, Bond.rev_site]
          exact ⟨g2, g1, g4, g3⟩) hss
      rw [d1_comm x' x, hol_rev] at h1
      have h2 : ‖Ad (U.hol γ)⁻¹ (Dfw (PairConcrete.aC S) U μ (H ν) x) -
          Dfw (PairConcrete.aC S) U μ (H ν) x'‖ =
          ‖Ad (U.hol γ) (Dfw (PairConcrete.aC S) U μ (H ν) x') -
            Dfw (PairConcrete.aC S) U μ (H ν) x‖ := by
        rw [← SupportCont.opNorm_Ad_unitary (hol_isU hU γ) (Ad (U.hol γ)⁻¹ _ - _), Ad_sub, ← Ad_mul,
          mul_inv_cancel, Ad_one, norm_sub_rev]
      rwa [h2] at h1

/-! ### The field with parameters -/

open Classical in
/-- **The sum of `eq:parameter-decay` for data at a distance** (Core `eq:summation`,
`eq:step-field-distance`, and the proof of `lem:boundary-field-first`, "The bound"): for data of
size `Bi` in the units at bonds whose first ends have the weighted distance of at least `D` from a
point `y`, at most `nb` of them at one point, half of the rate gives the factor `e^{-δ₅D/2}` and the
other half the sum over the bonds. -/
theorem sum_exp_neg_dB_mul_le_of_card_le {δ₅ : ℝ} (hδ : 0 < δ₅)
    (hr : S.toContSeq.r1 (1 / 2) δ₅ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {ι : Type*}
    (bond : ι → SequenceIndex.LBond S) (F : Finset ι) (g : ι → ℝ) {nb : ℕ} (y : Bp S)
    (hnb : ∀ y', (F.filter fun i ↦ layerInitialCenter (bond i) = y').card ≤ nb)
    {Bi : ℝ} (hB0 : 0 ≤ Bi) (hB : ∀ i ∈ F, (bond i).ac * g i ≤ Bi) {D : ℝ}
    (hD : ∀ i ∈ F, D ≤ dB S (layerInitialCenter (bond i)) y) :
    ∑ i ∈ F, Real.exp (-(δ₅ * dB S (layerInitialCenter (bond i)) y)) * (bond i).ac * g i ≤
      nb * S.toContSeq.c1 (1 / 2) δ₅ * Bi * Real.exp (-(δ₅ / 2 * D)) := by
  have hterm : ∀ i ∈ F, Real.exp (-(δ₅ * dB S (layerInitialCenter (bond i)) y)) * (bond i).ac * g i ≤
      Real.exp (-(δ₅ / 2 * D)) * Bi * Real.exp (-(δ₅ / 2 * dB S y (layerInitialCenter (bond i)))) := by
    intro i hi
    have hcomm : dB S y (layerInitialCenter (bond i)) = dB S (layerInitialCenter (bond i)) y :=
      S.dF_comm _ _
    rw [hcomm]
    set d := dB S (layerInitialCenter (bond i)) y
    have e : Real.exp (-(δ₅ * d)) = Real.exp (-(δ₅ / 2 * d)) * Real.exp (-(δ₅ / 2 * d)) := by
      rw [← Real.exp_add]; ring_nf
    have hω : Real.exp (-(δ₅ / 2 * d)) ≤ Real.exp (-(δ₅ / 2 * D)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hD i hi) (by positivity)))
    rw [e]
    calc Real.exp (-(δ₅ / 2 * d)) * Real.exp (-(δ₅ / 2 * d)) * (bond i).ac * g i
        = Real.exp (-(δ₅ / 2 * d)) * (Real.exp (-(δ₅ / 2 * d)) * ((bond i).ac * g i)) := by ring
      _ ≤ Real.exp (-(δ₅ / 2 * d)) * (Real.exp (-(δ₅ / 2 * D)) * Bi) :=
          mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (hB i hi) (Real.exp_pos _).le).trans
            (mul_le_mul_of_nonneg_right hω hB0)) (Real.exp_pos _).le
      _ = _ := by ring
  have hsum := RetainedUnit.block_summation S (δ := δ₅ / 2) (by positivity)
    (by rw [show 2 * (δ₅ / 2) = δ₅ by ring]; exact hr) y
  rw [show 2 * (δ₅ / 2) = δ₅ by ring] at hsum
  have hω0 : 0 ≤ Real.exp (-(δ₅ / 2 * D)) * Bi := mul_nonneg (Real.exp_pos _).le hB0
  calc _ ≤ ∑ i ∈ F, Real.exp (-(δ₅ / 2 * D)) * Bi *
          Real.exp (-(δ₅ / 2 * dB S y (layerInitialCenter (bond i)))) := Finset.sum_le_sum hterm
    _ = Real.exp (-(δ₅ / 2 * D)) * Bi * ∑ y' : Bp S,
          ∑ i ∈ F.filter (fun i ↦ layerInitialCenter (bond i) = y'),
            Real.exp (-(δ₅ / 2 * dB S y (layerInitialCenter (bond i)))) := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise]
    _ = Real.exp (-(δ₅ / 2 * D)) * Bi * ∑ y' : Bp S,
          ((F.filter fun i ↦ layerInitialCenter (bond i) = y').card : ℝ) *
            Real.exp (-(δ₅ / 2 * dB S y y')) := by
        congr 1
        refine Finset.sum_congr rfl fun y' _ ↦ ?_
        rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]), Finset.sum_const,
          nsmul_eq_mul]
    _ ≤ Real.exp (-(δ₅ / 2 * D)) * Bi * ∑ y' : Bp S, nb * Real.exp (-(δ₅ / 2 * dB S y y')) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y' _ ↦
          mul_le_mul_of_nonneg_right (by exact_mod_cast hnb y') (Real.exp_pos _).le) hω0
    _ ≤ Real.exp (-(δ₅ / 2 * D)) * Bi * (nb * S.toContSeq.c1 (1 / 2) δ₅) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum nb.cast_nonneg) hω0
    _ = _ := by ring

/-- The sum over the bonds of a layer whose first ends have the weighted distance of at least `D` from
a point `y` (Core, `eq:step-field-distance`). -/
theorem step_field_sum_le_of_le_dist (hRM : S.L ≤ S.R * S.L ^ S.mM) {δ₅ : ℝ} (hδ : 0 < δ₅)
    (hr : S.toContSeq.r1 (1 / 2) δ₅ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {ι : Type*} [Fintype ι]
    (bond : ι → SequenceIndex.LBond S) (hinj : Function.Injective bond) (n : ℕ) (F : Finset ι) (g : ι → ℝ)
    (hlayer : ∀ i ∈ F, (bond i).scale = n) {Bi : ℝ} (hB0 : 0 ≤ Bi)
    (hB : ∀ i, (bond i).ac * g i ≤ Bi) (y : Bp S) {D : ℝ}
    (hD : ∀ i ∈ F, D ≤ dB S (layerInitialCenter (bond i)) y) :
    ∑ i ∈ F, Real.exp (-(δ₅ * dB S (layerInitialCenter (bond i)) y)) * (bond i).ac * g i ≤
      4 * S.toContSeq.c1 (1 / 2) δ₅ * Bi * Real.exp (-(δ₅ / 2 * D)) := by
  classical
  refine mod_cast sum_exp_neg_dB_mul_le_of_card_le hδ hr bond F g (nb := 4) y (fun y' ↦ ?_) hB0
    (fun i _ ↦ hB i) hD
  have hsub : (F.filter fun i ↦ layerInitialCenter (bond i) = y').map ⟨bond, hinj⟩ ⊆
      Finset.univ.filter fun c : SequenceIndex.LBond S ↦ layerInitialCenter c = y' ∧ c.scale = n := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hc
    have hi' := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'.2, hlayer i hi'.1⟩
  have := (Finset.card_le_card hsub).trans (fiber_scale_card_le hRM y' n)
  rwa [Finset.card_map] at this

variable [NeZero N] {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Torus" => Tor (ellT S.L S.mT)
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "Src" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S)
local notation "Q4" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
  Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)

open scoped Classical in
/-- **`lem:step-field-pairs`** (Core): in the setting of `lem:step-field`, for a set `X` of sites in the
blocks of points of scales of at most `i ≤ n`, on whose bonds `𝐔 = e^{ia₀A'}U` with a gauge field `U`
and `a_j ‖A'‖, a_j² ‖∇_U A'‖ ≤ α`, `6L³α ≤ 1`, in the unit of the block of each site, the field
`𝓗° = 𝓗_n(s; 𝔟) - 𝓗_n(s; 0)` satisfies the bounds `eq:step-field-pairs` in the unit `a_n` with the
factor `(L³ω_M)^{max{0, n-i-1}}`, and with the further factor `e^{-δ₅D₀/2}`, `δ₅ = θ/2`, if the weighted
distances `d(y)` of the points of these blocks from the bonds of `𝔟` are at least
`D₀ + 27M max{0, n-j-1}`.  For `i = n`, `n` the last order of the sequence, the first factor is one and
the condition on the scales holds at every site. -/
theorem step_field_pairs {G : GaugeGroup N} (hG : G.LieInput) {m n : ℕ} {Yc : Set Torus}
    {κp β B δ θ ccube cE γ : ℝ} {RX : ℕ} {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad S N → (SequenceIndex.LBond S → Mat) →L[ℂ] F1} {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad S N → (SequenceIndex.LBond S → Mat) →L[ℂ] F1}
    {ωT : IT → RWalk hD RW} {KT : IT → Quad S N → Src →L[ℂ] F1} {c₁₂ C₁₉ a₃ a₅ : ℝ}
    (hPF : PFConclusions hG m n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hC : 0 ≤ C₁₉) (hL : 11 ≤ S.L) (h27 : 27 ≤ S.R) (hθ : 0 < θ)
    (hr : S.toContSeq.r1 (1 / 2) (θ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hc1 : 0 ≤ S.toContSeq.c1 (1 / 2) (θ / 2)) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hLω : (S.L : ℝ) ^ 3 * Real.exp (-(27 / 2 * (θ / 2) * (S.L ^ S.mM : ℕ))) ≤ 1)
    (σ : Finset Torus) (hσ : (σ : Set Torus) ⊆ paramCubes (S := S) m n Yc)
    (U₀ : Config N (SequenceAverages.N0 S)) (t : σ → ℂ) (v : Q4) (hv : LieCQuad G v)
    (hanti : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      (YSigma (S := S) m n Yc σ) (Quad.move U₀ v)) (ht : ∀ c, ‖t c‖ < Real.exp κp)
    (𝔟 : retainedTripleSetRows (S := S) (ZSigma hD m n Yc σ) → Mat) (h𝔟l : ∀ c, 𝔟 c ∈ G.lieC)
    (h𝔟s : Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ ↦ 1) 𝔟 ≤ c₁₂)
    (hlayer : ∀ c, 𝔟 c ≠ 0 → c.val.scale = n ∧ S.toDomSeq.sc (layerInitialCenter c.val).1 = n)
    {Bb : ℝ} (hBb0 : 0 ≤ Bb) (hBb : ∀ c, c.val.ac * ‖𝔟 c‖ ≤ Bb)
    -- the gauge field of the pair
    {U : Config N (SequenceAverages.N0 S)} (hU : U.IsGaugeField) (A' : Forms) {X : Set Fine} {i : ℕ}
    (hin : i ≤ n) (hsc : ∀ x ∈ X, S.toDomSeq.sc x ≤ i) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : 6 * (S.L : ℝ) ^ 3 * α ≤ 1)
    (hUA : ∀ μ y, y ∈ X → y + unit _ μ ∈ X →
      (Quad.move U₀ v).U μ y = expU (Complex.I • (((a0 S : ℝ) : ℂ) • A' μ y)) * U μ y)
    (hA1 : ∀ μ y, y ∈ X → y + unit _ μ ∈ X → vectorBlockSpacing S y * ‖A' μ y‖ ≤ α)
    (hA2 : ∀ μ κ y, y ∈ X → y + unit _ κ ∈ X → y + unit _ μ ∈ X → y + unit _ κ + unit _ μ ∈ X →
      vectorBlockSpacing S y ^ 2 * ‖Dfw (PairConcrete.aC S) U κ (A' μ) y‖ ≤ α) :
    let η₀ := 20 * C₁₉ * S.toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κp) * Bb
    let ω := Real.exp (-(27 / 2 * (θ / 2) * (S.L ^ S.mM : ℕ)))
    let H : Forms := (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t)
        (Quad.move U₀ v) 𝔟).val -
      (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) (Quad.move U₀ v) 0).val
    PairFieldBounds U β (η₀ * (S.L ^ 3 * ω) ^ (n - i - 1)) X n H ∧
      ∀ D₀ : ℝ, 0 ≤ D₀ → (∀ x ∈ X, ∀ c, 𝔟 c ≠ 0 →
        D₀ + 27 * (S.L ^ S.mM : ℕ) * ((n - S.toDomSeq.sc x - 1 : ℕ) : ℝ) ≤
          dB S (layerInitialCenter c.val) (blkPt x)) →
        PairFieldBounds U β (η₀ * Real.exp (-(1 / 2 * (θ / 2) * D₀)) *
          (S.L ^ 3 * ω) ^ (n - i - 1)) X n H := by
  intro η₀ ω H
  have hRM : S.L ≤ S.R * S.L ^ S.mM := L_le_RM hR
  have hω0 : 0 ≤ ω := (Real.exp_pos _).le
  have hη₀ : 0 ≤ η₀ := by
    have := Real.exp_pos (112 * κp)
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) hc1) this.le) hBb0
  refine ⟨fieldBounds_pairs_of_yNorm hL hRM hU A' H hin hβ0 hβ1 hη₀ hω0 hLω hα0 hα hsc hUA hA1 hA2
    fun x _ ↦ ?_, fun D₀ _ hdist ↦ fieldBounds_pairs_of_yNorm hL hRM hU A' H hin hβ0 hβ1
      (mul_nonneg hη₀ (Real.exp_pos _).le) hω0 hLω hα0 hα hsc hUA hA1 hA2 fun x hx ↦ ?_⟩
  · have h1 := (step_field_i hG hPF hC (by omega) h27 hθ hr σ hσ U₀ t v hv hanti hadm ht 𝔟 h𝔟l h𝔟s
      hlayer hBb0 hBb).2.2.2 (blkPt x)
    rw [sc_bcB] at h1
    exact h1
  · obtain ⟨-, -, -, -, hdecay, -, -⟩ := hPF σ hσ U₀ t v hv hanti hadm ht
    have h0l : ∀ c, (0 : retainedTripleSetRows (S := S) (ZSigma hD m n Yc σ) → Mat) c ∈ G.lieC :=
      fun _ ↦ (G.lieCSubmodule hG).zero_mem
    have hnn : ∀ f : retainedTripleSetRows (S := S) (ZSigma hD m n Yc σ) → Mat,
        0 ≤ retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ ↦ 1) f := fun f ↦
      Real.sSup_nonneg fun x ⟨c, hc⟩ ↦ by
        rw [hc]
        exact mul_nonneg (by
          unfold retainedAverageLayerWeight
          exact mul_nonneg zero_le_one (Real.rpow_nonneg c.val.ac_pos.le _)) (norm_nonneg _)
    have hnb0 : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ ↦ 1)
        (0 : retainedTripleSetRows (S := S) (ZSigma hD m n Yc σ) → Mat) ≤ c₁₂ := by
      have hz : retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ ↦ 1)
          (0 : retainedTripleSetRows (S := S) (ZSigma hD m n Yc σ) → Mat) = 0 := by
        refine le_antisymm ?_ (hnn 0)
        unfold retainedTripleSetLayerNorm
        exact Real.sSup_nonpos fun x ⟨c, hc⟩ ↦ by rw [hc]; simp
      rw [hz, mul_zero]
      exact (mul_nonneg (Real.exp_pos _).le (hnn 𝔟)).trans h𝔟s
    have hd := hdecay 𝔟 0 h𝔟l h0l h𝔟s hnb0 (blkPt x)
    have hsum := step_field_sum_le_of_le_dist hRM (δ₅ := θ / 2) (by positivity) hr
      (fun c : retainedTripleSetRows (S := S) (ZSigma hD m n Yc σ) ↦ c.val) Subtype.val_injective n
      (Finset.univ.filter fun c ↦ 𝔟 c ≠
        (0 : retainedTripleSetRows (S := S) (ZSigma hD m n Yc σ) → Mat) c)
      (fun c ↦ ‖𝔟 c - (0 : retainedTripleSetRows (S := S) (ZSigma hD m n Yc σ) → Mat) c‖)
      (fun c hc ↦ (hlayer c (Finset.mem_filter.1 hc).2).1) hBb0
      (fun c ↦ by rw [Pi.zero_apply, sub_zero]; exact hBb c) (blkPt x)
      (fun c hc ↦ hdist x hx c (Finset.mem_filter.1 hc).2)
    have hexp : Real.exp (-(θ / 2 / 2 * (D₀ + 27 * (S.L ^ S.mM : ℕ) *
        ((n - S.toDomSeq.sc x - 1 : ℕ) : ℝ)))) =
        Real.exp (-(1 / 2 * (θ / 2) * D₀)) * ω ^ (n - S.toDomSeq.sc x - 1) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [hexp] at hsum
    refine hd.trans ((mul_le_mul_of_nonneg_left hsum
      (mul_nonneg hC (Real.exp_pos _).le)).trans_eq ?_)
    ring

end CoreLean.WilsonLoop

end
