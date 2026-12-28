module

public import CoreLean.SA2d
public import CoreLean.LP5a
public import CoreLean.CubeField2
public import CoreLean.CubeField3

@[expose] public section

/-! # `lem:cube-field`: the modulus

BALABAN_CORE.tex (`959793639893`), proof of `lem:cube-field`, "The modulus": "Since `Θ(x') = E^{−1}Θ(x)𝐔(γ)`, for
`g ≔ ∇_{𝐔,μ}𝓗'_ν`, `Ad_{Θ(x')}g(x') − Ad_{Θ(x)}g(x) = Ad_E^{−1}Ad_{Θ(x)}(Ad_{𝐔(γ)}g(x') − g(x)) +
(Ad_E^{−1} − 1)Ad_{Θ(x)}g(x)`, whose norm, multiplied by `a_n²`, is at most `2K(1 + 5c_ζ)ηϱ^{β_d} + K(1 + c_ζ)ηϱ`. The
difference of the values of `𝖾(𝔥_μ, 𝐀_ν(· + e))` at `x'` and `x` is at most
`8‖𝔥‖_∞|x − x'|₁‖∇_{id}𝐀‖_∞ + 8|x − x'|₁‖∇_{id}𝔥‖_∞‖𝐀‖_∞` … With `ϱ ⩽ ϱ^{β_d}` the transported difference of
`∇_{id}𝐀`, with the trivial transports, is at most `C'(1 + c_ζ)ηϱ^{β_d}a_n^{−2}` for the pairs of sites of `□^{∼4}`. If
one of two sites of `□₀` at an `ℓ¹`-distance of at most `a_n` is not a site of `□^{∼4}` at which the differences are
formed in `□^{∼4}`, both lie within the distance `2a_n` of the complement of `□^{∼4}`, where `ζ` and `𝐀` and its
differences vanish."

`CubeFieldHyp.holder_A`: in the setting of `CubeFieldHyp`,
`‖∇_{id}𝐀‖^{(n)}_{β,X₀} ⩽ 6‖∇_𝐔(ζ𝓗)‖^{(n)}_{β,X₄} + 3‖∇_𝐔(ζ𝓗)‖_{∞,X₄} + 18a_n‖𝔥‖_{∞,X₄}‖∇_{id}𝐀‖_{∞,X₀} +
24a_n‖∇_{id}𝔥‖_{∞,X₄}‖𝓗‖_{∞,X₄}`. A pair whose cells meet a site where `ζ ≠ 0` has its box in `X₄` (`pairBox_near`,
`CubeFieldHyp.zdeep`); there the identity `gauge_difference_identity` holds at both sites, and the four differences
are bounded as in the core (`Ad_inv_near` with `‖E^{±1} − id‖ ⩽ ϱ/4`, `norm_comm_le`, `norm_Ad_exp_sub_Ad_exp_le`,
`path_difference_le_K` with the trivial transports). Otherwise both differences vanish (`CubeFieldHyp.grad_A_cases`). -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {n : ℕ} {X₄ X₀ : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
  {Θ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {h : Form1 N (SequenceAverages.N0 S)}
  {ζ : Site (SequenceAverages.N0 S) → ℝ}

omit [NeZero N] in
theorem hol_triv (γ : List (Bond (SequenceAverages.N0 S))) :
    Config.hol (fun _ _ => (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ)) γ = 1 :=
  RelativeAverage.hol_oneC γ

/-- **The factors of `E = 𝐔^Θ(γ)`**: at a bond of `X₄`, `𝐔^Θ(b) = e^X` with `‖X‖ ⩽ a₀‖𝔥‖_{∞,X₄}`. -/
theorem CubeFieldHyp.gauge_val (hc : CubeFieldHyp S n X₄ X₀ U Θ h ζ) {b : Bond (SequenceAverages.N0 S)}
    (hb : b.site ∈ fineSet S X₄ ∧ b.plus ∈ fineSet S X₄) :
    ∃ X : Mat, ‖X‖ ≤ a0 S * sup1On S X₄ h ∧ (U.gauge Θ).val b = expU X := by
  have ha := a0_pos S
  obtain ⟨y, κ, s⟩ := b
  have hnorm : ∀ z, z ∈ bondsOf (fineSet S X₄) κ → ‖(Complex.I * aC S) • h κ z‖ ≤ a0 S * sup1On S X₄ h := fun z hz => by
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    exact mul_le_mul_of_nonneg_left (le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) =>
      q.2 ∈ bondsOf (fineSet S X₄) q.1) (f := fun q => ‖h q.1 q.2‖) (a := (κ, z)) hz) ha.le
  cases s
  · have hpl : Bond.plus ⟨y, κ, false⟩ = y - unit _ κ := by simp [Bond.plus]
    have hs : Bond.site ⟨y, κ, false⟩ = y := rfl
    rw [hpl, hs] at hb
    have hy : y - unit _ κ + unit _ κ = y := sub_add_cancel _ _
    have hbond : y - unit _ κ ∈ bondsOf (fineSet S X₄) κ := ⟨hb.2, by rw [hy]; exact hb.1⟩
    refine ⟨-((Complex.I * aC S) • h κ (y - unit _ κ)), by rw [norm_neg]; exact hnorm _ hbond, ?_⟩
    have hval : (U.gauge Θ).val ⟨y, κ, false⟩ = ((U.gauge Θ) κ (y - unit _ κ))⁻¹ := by simp [Config.val]
    rw [hval, hc.gauge κ _ ⟨hc.sub hbond.1, hc.sub hbond.2⟩, expU_inv]
  · have hpl : Bond.plus ⟨y, κ, true⟩ = y + unit _ κ := by simp [Bond.plus]
    have hs : Bond.site ⟨y, κ, true⟩ = y := rfl
    rw [hpl, hs] at hb
    refine ⟨(Complex.I * aC S) • h κ y, hnorm y hb, ?_⟩
    have hval : (U.gauge Θ).val ⟨y, κ, true⟩ = (U.gauge Θ) κ y := by simp [Config.val]
    rw [hval, hc.gauge κ y ⟨hc.sub hb.1, hc.sub hb.2⟩]

/-- **`‖E^{±1} − id‖ ⩽ 4a₀|γ|‖𝔥‖_{∞,X₄}`** for a path in `X₄` with `a₀|γ| ⩽ a_n`. -/
theorem CubeFieldHyp.hol_near (hc : CubeFieldHyp S n X₄ X₀ U Θ h ζ) {γ : List (Bond (SequenceAverages.N0 S))}
    (hγ : ∀ b ∈ γ, b.site ∈ fineSet S X₄ ∧ b.plus ∈ fineSet S X₄) (hlen : a0 S * γ.length ≤ sp S.L S.k n) :
    ‖(((U.gauge Θ).hol γ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ 4 * (a0 S * γ.length) * sup1On S X₄ h ∧
      ‖((((U.gauge Θ).hol γ)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤
        4 * (a0 S * γ.length) * sup1On S X₄ h := by
  have ha := a0_pos S
  have hsh : 0 ≤ sup1On S X₄ h := supOn_nonneg fun _ => norm_nonneg _
  set ε := 2 * (a0 S * sup1On S X₄ h) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hsn : sp S.L S.k n * sup1On S X₄ h ≤ 1 / 16 := hc.hsup
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos n
  -- `a₀‖𝔥‖ ⩽ 1/48`
  have h1 : a0 S * sup1On S X₄ h ≤ 1 / 32 := by
    have := mul_le_mul_of_nonneg_right hc.a0_le hsh
    nlinarith only [this, hsn]
  have hfac : ∀ b ∈ γ, ‖(((U.gauge Θ).val b : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ ε ∧
      ‖((((U.gauge Θ).val b)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ ε := fun b hb => by
    obtain ⟨X, hX, he⟩ := hc.gauge_val (hγ b hb)
    have hX1 : ‖X‖ ≤ 1 := hX.trans (by linarith only [h1])
    have hX1' : ‖-X‖ ≤ 1 := by rw [norm_neg]; exact hX1
    rw [he, expU_inv, expU_val, expU_val]
    refine ⟨(norm_exp_sub_one_le_two hX1).trans ?_, (norm_exp_sub_one_le_two hX1').trans ?_⟩
    · rw [hε]; linarith only [hX]
    · rw [norm_neg, hε]; linarith only [hX]
  -- the length condition of `one_add_pow_le`
  have hmε : (γ.length : ℝ) * ε ≤ 1 / 2 := by
    have : (γ.length : ℝ) * ε = 2 * ((a0 S * γ.length) * sup1On S X₄ h) := by rw [hε]; ring
    rw [this]
    have := mul_le_mul_of_nonneg_right hlen hsh
    linarith only [this, hsn]
  have hpow := WalkFamilies.one_add_pow_le hε0 γ.length hmε
  have e4 : 2 * (γ.length : ℝ) * ε = 4 * (a0 S * γ.length) * sup1On S X₄ h := by rw [hε]; ring
  constructor
  · have := norm_prod_sub_one_le_pow hε0 (γ.map (U.gauge Θ).val) fun g hg => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hg
      exact (hfac b hb).1
    rw [List.length_map] at this
    show ‖(((γ.map (U.gauge Θ).val).prod : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ _
    linarith only [this, hpow, e4]
  · have hinv : ((U.gauge Θ).hol γ)⁻¹ = ((γ.map (U.gauge Θ).val).map (fun g => g⁻¹)).reverse.prod := by
      show ((γ.map (U.gauge Θ).val).prod)⁻¹ = _
      rw [List.prod_inv_reverse]
    rw [hinv]
    have := norm_prod_sub_one_le_pow hε0 (((γ.map (U.gauge Θ).val).map (fun g => g⁻¹)).reverse) fun g hg => by
      rw [List.mem_reverse] at hg
      obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hg'
      exact (hfac b hb).2
    rw [List.length_reverse, List.length_map, List.length_map] at this
    linarith only [this, hpow, e4]

omit [NeZero N] in
theorem triv_val (b : Bond (SequenceAverages.N0 S)) :
    Config.val (fun _ _ => (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ)) b = 1 := by
  simp [Config.val]

/-- **The Hölder number of `∇_{id}𝐀` on `X₀`** (see the module documentation). -/
theorem CubeFieldHyp.holder_A (hc : CubeFieldHyp S n X₄ X₀ U Θ h ζ) (hnk : n ≤ S.k)
    (H : Form1 N (SequenceAverages.N0 S)) {βd : ℝ} (hβ1 : βd ≤ 1) :
    holderGradOn S X₀ n (fun _ _ => 1) βd (cubeFieldA S Θ ζ H) ≤
      6 * holderGradOn S X₄ n U βd (zetaField S ζ H) + 3 * supGradOn S X₄ U (zetaField S ζ H) +
      18 * (sp S.L S.k n * sup1On S X₄ h * supGradOn S X₀ (fun _ _ => 1) (cubeFieldA S Θ ζ H)) +
      24 * (sp S.L S.k n * supGradOn S X₄ (fun _ _ => 1) h * sup1On S X₄ H) := by
  set A := cubeFieldA S Θ ζ H with hAdef
  set H' := zetaField S ζ H with hH'def
  have ha := a0_pos S
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos n
  have hLr : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hLn : (0 : ℝ) < (S.L : ℝ) ^ n := pow_pos hLr n
  have haLn : a0 S * (S.L : ℝ) ^ n = sp S.L S.k n := by simp only [sp, a0]; ring
  have hHol4 : 0 ≤ holderGradOn S X₄ n U βd H' := holderNormOn_nonneg
  have hG4 : 0 ≤ supGradOn S X₄ U H' := supOn_nonneg fun _ => norm_nonneg _
  have hsh : 0 ≤ sup1On S X₄ h := supOn_nonneg fun _ => norm_nonneg _
  have hG0 : 0 ≤ supGradOn S X₀ (fun _ _ => 1) A := supOn_nonneg fun _ => norm_nonneg _
  have hGh : 0 ≤ supGradOn S X₄ (fun _ _ => 1) h := supOn_nonneg fun _ => norm_nonneg _
  have hS4 : 0 ≤ sup1On S X₄ H := supOn_nonneg fun _ => norm_nonneg _
  have hL3 : (3 : ℝ) ≤ (S.L : ℝ) ^ n := by
    have h3 := hc.a0_le
    rw [← haLn] at h3
    nlinarith only [h3, ha]
  have hB0 : 0 ≤ 6 * holderGradOn S X₄ n U βd H' + 3 * supGradOn S X₄ U H' +
      18 * (sp S.L S.k n * sup1On S X₄ h * supGradOn S X₀ (fun _ _ => 1) A) +
      24 * (sp S.L S.k n * supGradOn S X₄ (fun _ _ => 1) h * sup1On S X₄ H) := by positivity
  refine (holderNormOn_le_iff hB0).2 fun i x x' γ hbox hne hd hγ => ?_
  obtain ⟨μ, ν⟩ := i
  rw [hol_triv, Ad_one]
  have hn := fourD1_lt S hnk hd
  have hO := squareOffsets_nonempty μ ν
  have h0 : (0 : Fin 4 → ℤ) ∈ squareOffsets μ ν := by simp [squareOffsets]
  have hoμ : (Pi.single μ 1 : Fin 4 → ℤ) ∈ squareOffsets μ ν := by simp [squareOffsets]
  have hoν : (Pi.single ν 1 : Fin 4 → ℤ) ∈ squareOffsets μ ν := by simp [squareOffsets]
  have hoμν : (Pi.single μ 1 + Pi.single ν 1 : Fin 4 → ℤ) ∈ squareOffsets μ ν := by simp [squareOffsets]
  have uμν : (fun κ => ((((Pi.single μ 1 + Pi.single ν 1 : Fin 4 → ℤ)) κ : ℤ) :
      ZMod (SequenceAverages.N0 S))) = unit _ μ + unit _ ν := by
    rw [← unit_eq_single, ← unit_eq_single]; funext κ; simp
  have hpx : Blocks.d1 x x + Blocks.d1 x x' = Blocks.d1 x x' := by rw [Transports.d1_self, zero_add]
  have hpx' : Blocks.d1 x x' + Blocks.d1 x' x' = Blocks.d1 x x' := by rw [Transports.d1_self, add_zero]
  have off : ∀ (Y : Set (Tor (ellT S.L S.mT))), pairBox S (squareOffsets μ ν) hO x x' ⊆ Y →
      ∀ p, Blocks.d1 x p + Blocks.d1 p x' = Blocks.d1 x x' →
      p ∈ fineSet S Y ∧ p + unit _ μ ∈ fineSet S Y ∧ p + unit _ ν ∈ fineSet S Y ∧
        p + unit _ μ + unit _ ν ∈ fineSet S Y := fun Y hY p hp => by
    have a0' := pairBox_offset S hO h0 hp hn
    have a1 := pairBox_offset S hO hoμ hp hn
    have a2 := pairBox_offset S hO hoν hp hn
    have a3 := pairBox_offset S hO hoμν hp hn
    rw [unit_eq_single] at a1 a2
    rw [uμν, ← add_assoc] at a3
    have e0 : (p + fun κ => (((0 : Fin 4 → ℤ) κ : ℤ) : ZMod (SequenceAverages.N0 S))) = p := by
      funext κ; simp
    rw [e0] at a0'
    exact ⟨hY a0', hY a1, hY a2, hY a3⟩
  obtain ⟨x0, x1, x2, x3⟩ := off X₀ hbox x hpx
  obtain ⟨y0, y1, y2, y3⟩ := off X₀ hbox x' hpx'
  set s₀ : ℝ := (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ n with hs₀
  have hd1 : (1 : ℝ) ≤ (Blocks.d1 x x' : ℝ) := by exact_mod_cast Transports.d1_pos hne
  have hs₀0 : 0 < s₀ := div_pos (by linarith only [hd1]) hLn
  have hs₀1 : s₀ ≤ 1 := (div_le_one hLn).2 (by exact_mod_cast hd)
  have hw0 : 0 ≤ s₀ ^ (-βd) := Real.rpow_nonneg hs₀0.le _
  have hws : s₀ ^ (-βd) * s₀ ≤ 1 := by
    have e : s₀ ^ (-βd) * s₀ = s₀ ^ (-βd + 1) := by rw [Real.rpow_add hs₀0, Real.rpow_one]
    rw [e]; exact Real.rpow_le_one hs₀0.le hs₀1 (by linarith only [hβ1])
  have hlenγ : a0 S * γ.length = s₀ * sp S.L S.k n := by
    rw [hγ.2.2, hs₀, ← haLn]; field_simp
  -- the case where `ζ` vanishes at the four sites
  have hzero : ∀ y, ζ y = 0 → ζ (y + unit _ μ) = 0 → Transports.gradU (aC S) (fun _ _ => 1) A (μ, ν) y = 0 :=
    fun y hy hyμ => by
      have h0' : ∀ w, ζ w = 0 → A ν w = 0 := fun w hw => by
        simp only [hAdef, cubeFieldA, zetaField, hw, Complex.ofReal_zero, zero_smul]
        simp [Ad]
      simp only [Transports.gradU, Dfw, h0' y hy, h0' _ hyμ, Ad_one, sub_self, smul_zero]
  by_cases hz : ζ x = 0 ∧ ζ (x + unit _ μ) = 0 ∧ ζ x' = 0 ∧ ζ (x' + unit _ μ) = 0
  · rw [hzero x hz.1 hz.2.1, hzero x' hz.2.2.1 hz.2.2.2, sub_zero, norm_zero, mul_zero]
    exact hB0
  -- the box of the pair lies in `X₄`
  have hbox4 : pairBox S (squareOffsets μ ν) hO x x' ⊆ X₄ := by
    intro z hzb
    obtain ⟨hzx, hzx'⟩ := pairBox_near S hO (squareOffsets_range μ ν) hzb
    have hdL : (Blocks.d1 x x' : ℝ) ≤ (S.L : ℝ) ^ n := by exact_mod_cast hd
    have key : ∀ w y, w ∈ fineSet S X₀ → ζ w ≠ 0 → dist (S.ef y) (S.ef w) ≤ a0 S →
        dist z (S.ef y) ≤ ((Blocks.d1 x x' : ℝ) + 2) * a0 S → z ∈ X₄ := fun w y hw hzw hyw hzy => by
      refine hc.zdeep w hw hzw z ?_
      have t := dist_triangle z (S.ef y) (S.ef w)
      have : ((Blocks.d1 x x' : ℝ) + 2) * a0 S + a0 S ≤ 2 * sp S.L S.k n := by
        rw [← haLn]; nlinarith only [hdL, hL3, ha]
      linarith only [t, hzy, hyw, this]
    have hdμ : ∀ y : Site (SequenceAverages.N0 S), dist (S.ef y) (S.ef (y + unit _ μ)) ≤ a0 S := fun y => by
      rw [WalkFamilies.dist_ef_le_dinf, Blocks.dinf_comm]
      have : (Blocks.dinf (y + unit _ μ) y : ℝ) ≤ 1 := by exact_mod_cast CoreLean.dinf_add_unit y μ
      have he := eta_pos (k := S.k) S.Lpos
      show _ ≤ eta S.L S.k
      nlinarith only [this, he]
    have hself : ∀ y : Site (SequenceAverages.N0 S), dist (S.ef y) (S.ef y) ≤ a0 S := fun y => by
      rw [dist_self]; exact ha.le
    by_cases hzx0 : ζ x = 0
    · by_cases hzxμ : ζ (x + unit _ μ) = 0
      · by_cases hzx'0 : ζ x' = 0
        · have hzx'μ : ζ (x' + unit _ μ) ≠ 0 := fun h' => hz ⟨hzx0, hzxμ, hzx'0, h'⟩
          exact key _ x' y1 hzx'μ (hdμ x') hzx'
        · exact key x' x' y0 hzx'0 (hself x') hzx'
      · exact key _ x x1 hzxμ (hdμ x) hzx
    · exact key x x x0 hzx0 (hself x) hzx
  obtain ⟨z0, z1, z2, z3⟩ := off X₄ hbox4 x hpx
  obtain ⟨w0, w1, w2, w3⟩ := off X₄ hbox4 x' hpx'
  -- the identity at `x` and at `x'`
  have hid : ∀ y, y ∈ fineSet S X₄ → y + unit _ μ ∈ fineSet S X₄ →
      Transports.gradU (aC S) (fun _ _ => 1) A (μ, ν) y =
        Ad (Θ y) (Transports.gradU (aC S) U H' (μ, ν) y) -
          (aC S)⁻¹ • (Ad (expU ((Complex.I * aC S) • h μ y)) (A ν (y + unit _ μ)) - A ν (y + unit _ μ)) :=
    fun y hy hyμ => by
      have e := gauge_difference_identity U Θ H' μ ν y (h μ y) (hc.gauge μ y ⟨hc.sub hy, hc.sub hyμ⟩)
      rw [e]
      simp only [hAdef, hH'def, cubeFieldA]
      abel
  -- `Θ(x') = E^{−1}Θ(x)𝐔(γ)`
  set E := (U.gauge Θ).hol γ with hEdef
  have hchain := Transports.isPath_chain hγ.1
  have hend : endpt x γ = x' := by rw [← Transports.pend_eq_endpt]; exact hγ.2.1
  have hE : E = Θ x * U.hol γ * (Θ x')⁻¹ := by
    rw [hEdef, RegularAverages.hol_gauge U Θ γ x hchain, hend]
  have hΘ' : Θ x' = E⁻¹ * Θ x * U.hol γ := by rw [hE]; group
  -- the bounds of `E`
  have hγX : ∀ b ∈ γ, b.site ∈ fineSet S X₄ ∧ b.plus ∈ fineSet S X₄ := fun b hb => by
    have L0 := ladderIn_of_pairBox S hO h0 h0 hγ hn hbox4
    have e0 : (fun κ => (((0 : Fin 4 → ℤ) κ : ℤ) : ZMod (SequenceAverages.N0 S))) = 0 := by funext κ; simp
    rw [e0] at L0
    exact ⟨(L0 b hb).1, (L0 b hb).2.1⟩
  have hlenle : a0 S * γ.length ≤ sp S.L S.k n := by
    rw [hlenγ]; nlinarith only [hs₀1, hsp]
  obtain ⟨hE1, hEi1⟩ := hc.hol_near hγX hlenle
  set ε := 4 * (a0 S * γ.length) * sup1On S X₄ h with hεdef
  have hεs : ε ≤ s₀ / 4 := by
    rw [hεdef, hlenγ]
    have := hc.hsup
    nlinarith only [this, hs₀0]
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 := by linarith only [hεs, hs₀1]
  have hAdE : ∀ Z : Mat, ‖Ad E⁻¹ Z - Z‖ ≤ s₀ * ‖Z‖ := fun Z => by
    refine (Ad_inv_near hε1 hE1 hEi1 Z).trans ?_
    have hZ := norm_nonneg Z
    have k := mul_le_mul_of_nonneg_right hεs hZ
    have k2 := mul_nonneg hs₀0.le hZ
    linarith only [k, k2]
  have hAdE2 : ∀ Z : Mat, ‖Ad E⁻¹ Z‖ ≤ 2 * ‖Z‖ := fun Z => by
    have h1 := hAdE Z
    have h2 : ‖Ad E⁻¹ Z‖ ≤ ‖Ad E⁻¹ Z - Z‖ + ‖Z‖ := by
      calc ‖Ad E⁻¹ Z‖ = ‖(Ad E⁻¹ Z - Z) + Z‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    have := norm_nonneg Z
    nlinarith only [h1, h2, hs₀1, this]
  -- the Hölder term of `∇_𝐔(ζ𝓗)` on `X₄`
  set D := Ad (U.hol γ) (Transports.gradU (aC S) U H' (μ, ν) x') - Transports.gradU (aC S) U H' (μ, ν) x
    with hD
  have T1 : s₀ ^ (-βd) * ‖D‖ ≤ holderGradOn S X₄ n U βd H' :=
    (holderNormOn_le_iff (f := Transports.gradU (aC S) U H')
      (P := fun q x x' => pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ X₄)
      holderNormOn_nonneg).1 le_rfl (μ, ν) x x' γ hbox4 hne hd hγ
  -- the gradient of `ζ𝓗` at `x`
  have hgx : ‖Transports.gradU (aC S) U H' (μ, ν) x‖ ≤ supGradOn S X₄ U H' :=
    le_supOn (P := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) => PlaqIn (fineSet S X₄) q.1 q.2.1 q.2.2)
      (f := fun q => ‖Transports.gradU (aC S) U H' (q.1, q.2.1) q.2.2‖) (a := (μ, ν, x)) ⟨z0, z1, z2, z3⟩
  -- the differences of `𝔥_μ` and of `𝐀_ν`
  have hpre1 : ∀ π, π <+: γ → ∀ Z : Mat,
      ‖Ad (Config.hol (fun _ _ => (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ)) π) Z‖ ≤ 1 * ‖Z‖ := fun π _ Z => by
    rw [hol_triv, Ad_one, one_mul]
  have hbd1 : ∀ b ∈ γ, ∀ Z : Mat,
      ‖Ad (Config.val (fun _ _ => (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ)) b) Z‖ ≤ 1 * ‖Z‖ :=
    fun b _ Z => by rw [triv_val, Ad_one, one_mul]
  have Lμ := ladderIn_of_pairBox S hO h0 hoμ hγ hn hbox4
  rw [unit_eq_single] at Lμ
  have Lν := ladderIn_of_pairBox S hO h0 hoν hγ hn hbox
  rw [unit_eq_single] at Lν
  have hhdiff := path_difference_le_K (fun _ _ => 1) h (μ := μ) hγ.1 Lμ le_rfl hpre1 hbd1
  rw [hol_triv, Ad_one, hγ.2.1, one_pow, one_mul] at hhdiff
  have hAdiff := path_difference_le_K (fun _ _ => 1) A (μ := ν) hγ.1 Lν le_rfl hpre1 hbd1
  rw [hol_triv, Ad_one, hγ.2.1, one_pow, one_mul] at hAdiff
  have hstep : ∀ y, PlaqIn (fineSet S X₀) μ ν y →
      ‖A ν (y + unit _ μ) - A ν y‖ ≤ a0 S * supGradOn S X₀ (fun _ _ => 1) A := fun y hy => by
    have hg : ‖Transports.gradU (aC S) (fun _ _ => 1) A (μ, ν) y‖ ≤ supGradOn S X₀ (fun _ _ => 1) A :=
      le_supOn (P := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) =>
        PlaqIn (fineSet S X₀) q.1 q.2.1 q.2.2)
        (f := fun q => ‖Transports.gradU (aC S) (fun _ _ => 1) A (q.1, q.2.1) q.2.2‖) (a := (μ, ν, y)) hy
    have e : ‖A ν (y + unit _ μ) - A ν y‖ = a0 S * ‖Transports.gradU (aC S) (fun _ _ => 1) A (μ, ν) y‖ := by
      show _ = a0 S * ‖(aC S)⁻¹ • (Ad (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ) (A ν (y + unit _ μ)) - A ν y)‖
      rw [Ad_one, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le, mul_inv_cancel_left₀ ha.ne']
    rw [e]; exact mul_le_mul_of_nonneg_left hg ha.le
  have hA10 : ‖A ν (x' + unit _ μ) - A ν (x + unit _ μ)‖ ≤
      3 * (a0 S * γ.length) * supGradOn S X₀ (fun _ _ => 1) A := by
    have e : A ν (x' + unit _ μ) - A ν (x + unit _ μ) =
        (A ν (x' + unit _ μ) - A ν x') + (A ν x' - A ν x) - (A ν (x + unit _ μ) - A ν x) := by abel
    rw [e]
    have k1 := hstep x' ⟨y0, y1, y2, y3⟩
    have k2 := hstep x ⟨x0, x1, x2, x3⟩
    have hγ1 : (1 : ℝ) ≤ γ.length := by rw [hγ.2.2]; exact hd1
    have k3 : a0 S * supGradOn S X₀ (fun _ _ => 1) A ≤ a0 S * γ.length * supGradOn S X₀ (fun _ _ => 1) A := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ1 ha.le) hG0
      linarith only [this]
    set p₁ := A ν (x' + unit _ μ) - A ν x' with hp₁
    set p₂ := A ν x' - A ν x with hp₂
    set p₃ := A ν (x + unit _ μ) - A ν x with hp₃
    have n1 := norm_sub_le (p₁ + p₂) p₃
    have n2 := norm_add_le p₁ p₂
    linarith only [n1, n2, k1, k2, k3, hAdiff]
  -- the commutator terms
  have hbx' : x' ∈ bondsOf (fineSet S X₄) μ := ⟨w0, w1⟩
  have hbx : x ∈ bondsOf (fineSet S X₄) μ := ⟨z0, z1⟩
  have hh' : ‖h μ x'‖ ≤ sup1On S X₄ h :=
    le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S X₄) q.1)
      (f := fun q => ‖h q.1 q.2‖) (a := (μ, x')) hbx'
  have hA0 := hc.norm_A_le H ν x1
  have hcomm : ‖(aC S)⁻¹ • (Ad (expU ((Complex.I * aC S) • h μ x')) (A ν (x' + unit _ μ)) -
      A ν (x' + unit _ μ)) -
      (aC S)⁻¹ • (Ad (expU ((Complex.I * aC S) • h μ x)) (A ν (x + unit _ μ)) - A ν (x + unit _ μ))‖ ≤
      6 * sup1On S X₄ h * (3 * (a0 S * γ.length) * supGradOn S X₀ (fun _ _ => 1) A) +
        8 * (a0 S * γ.length * supGradOn S X₄ (fun _ _ => 1) h) * (3 * sup1On S X₄ H) := by
    have e : (aC S)⁻¹ • (Ad (expU ((Complex.I * aC S) • h μ x')) (A ν (x' + unit _ μ)) - A ν (x' + unit _ μ)) -
        (aC S)⁻¹ • (Ad (expU ((Complex.I * aC S) • h μ x)) (A ν (x + unit _ μ)) - A ν (x + unit _ μ)) =
        (aC S)⁻¹ • (Ad (expU ((Complex.I * aC S) • h μ x')) (A ν (x' + unit _ μ) - A ν (x + unit _ μ)) -
          (A ν (x' + unit _ μ) - A ν (x + unit _ μ))) +
        (aC S)⁻¹ • (Ad (expU ((Complex.I * aC S) • h μ x')) (A ν (x + unit _ μ)) -
          Ad (expU ((Complex.I * aC S) • h μ x)) (A ν (x + unit _ μ))) := by
      rw [Ad_sub]; module
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_comm_le (S := S) (hc.a0_h_le hbx') _).trans ?_
      have := mul_le_mul hh' hA10 (norm_nonneg _) hsh
      nlinarith only [this]
    · have hX : ∀ Z : Mat, (Complex.I * aC S) • Z = Complex.I • (aC S • Z) := fun Z => by rw [mul_smul]
      rw [hX, hX]
      have hn1 : ∀ y, y ∈ bondsOf (fineSet S X₄) μ → ‖aC S • h μ y‖ ≤ 1 / 32 := fun y hy => by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]; exact hc.a0_h_le hy
      have k := norm_Ad_exp_sub_Ad_exp_le (hn1 x hbx) (hn1 x' hbx') (A ν (x + unit _ μ))
      rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le] at k
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
      have k' : (a0 S)⁻¹ * ‖Ad (expU (Complex.I • (aC S • h μ x'))) (A ν (x + unit _ μ)) -
          Ad (expU (Complex.I • (aC S • h μ x))) (A ν (x + unit _ μ))‖ ≤
          8 * ‖h μ x' - h μ x‖ * ‖A ν (x + unit _ μ)‖ := by
        calc _ ≤ (a0 S)⁻¹ * (8 * (a0 S * ‖h μ x' - h μ x‖) * ‖A ν (x + unit _ μ)‖) :=
              mul_le_mul_of_nonneg_left k (inv_nonneg.2 ha.le)
          _ = 8 * ‖h μ x' - h μ x‖ * ‖A ν (x + unit _ μ)‖ := by field_simp
      refine k'.trans ?_
      have := mul_le_mul hhdiff hA0 (norm_nonneg _) (by positivity)
      nlinarith only [this]
  -- assembling
  have hdec : Transports.gradU (aC S) (fun _ _ => 1) A (μ, ν) x' -
      Transports.gradU (aC S) (fun _ _ => 1) A (μ, ν) x =
      Ad E⁻¹ (Ad (Θ x) D) + (Ad E⁻¹ (Ad (Θ x) (Transports.gradU (aC S) U H' (μ, ν) x)) -
        Ad (Θ x) (Transports.gradU (aC S) U H' (μ, ν) x)) -
      ((aC S)⁻¹ • (Ad (expU ((Complex.I * aC S) • h μ x')) (A ν (x' + unit _ μ)) - A ν (x' + unit _ μ)) -
        (aC S)⁻¹ • (Ad (expU ((Complex.I * aC S) • h μ x)) (A ν (x + unit _ μ)) - A ν (x + unit _ μ))) := by
    rw [hid x' w0 w1, hid x z0 z1, hΘ', Ad_mul, Ad_mul, hD, Ad_sub, Ad_sub]
    abel
  rw [hdec]
  have hK1 : ‖Ad E⁻¹ (Ad (Θ x) D)‖ ≤ 6 * ‖D‖ :=
    (hAdE2 _).trans (by have := ((hc.adK x (hc.sub z0) D).1); linarith only [this])
  have hK2 : ‖Ad E⁻¹ (Ad (Θ x) (Transports.gradU (aC S) U H' (μ, ν) x)) -
      Ad (Θ x) (Transports.gradU (aC S) U H' (μ, ν) x)‖ ≤ s₀ * (3 * supGradOn S X₄ U H') := by
    refine (hAdE _).trans (mul_le_mul_of_nonneg_left ?_ hs₀0.le)
    exact ((hc.adK x (hc.sub z0) _).1).trans (by linarith only [hgx])
  have hDle : ‖D‖ ≤ s₀ ^ βd * holderGradOn S X₄ n U βd H' := by
    have e : ‖D‖ = s₀ ^ βd * (s₀ ^ (-βd) * ‖D‖) := by
      rw [← mul_assoc, ← Real.rpow_add hs₀0, add_neg_cancel, Real.rpow_zero, one_mul]
    rw [e]; exact mul_le_mul_of_nonneg_left T1 (Real.rpow_nonneg hs₀0.le _)
  have hsβ : s₀ ^ (-βd) * s₀ ^ βd = 1 := by rw [← Real.rpow_add hs₀0, neg_add_cancel, Real.rpow_zero]
  have htot := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hK1 hK2)) hcomm)
  rw [hlenγ] at htot
  set Q := 3 * supGradOn S X₄ U H' + 18 * (sp S.L S.k n * sup1On S X₄ h * supGradOn S X₀ (fun _ _ => 1) A) +
    24 * (sp S.L S.k n * supGradOn S X₄ (fun _ _ => 1) h * sup1On S X₄ H) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hfin : 6 * ‖D‖ + s₀ * (3 * supGradOn S X₄ U H') +
      (6 * sup1On S X₄ h * (3 * (s₀ * sp S.L S.k n) * supGradOn S X₀ (fun _ _ => 1) A) +
        8 * (s₀ * sp S.L S.k n * supGradOn S X₄ (fun _ _ => 1) h) * (3 * sup1On S X₄ H)) ≤
      6 * (s₀ ^ βd * holderGradOn S X₄ n U βd H') + s₀ * Q := by
    have e : 6 * ‖D‖ + s₀ * (3 * supGradOn S X₄ U H') +
        (6 * sup1On S X₄ h * (3 * (s₀ * sp S.L S.k n) * supGradOn S X₀ (fun _ _ => 1) A) +
          8 * (s₀ * sp S.L S.k n * supGradOn S X₄ (fun _ _ => 1) h) * (3 * sup1On S X₄ H)) =
        6 * ‖D‖ + s₀ * Q := by rw [hQ]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hDle (by norm_num : (0 : ℝ) ≤ 6)
    linarith only [this]
  have htot' := htot.trans hfin
  calc s₀ ^ (-βd) * ‖_‖ ≤ s₀ ^ (-βd) * (6 * (s₀ ^ βd * holderGradOn S X₄ n U βd H') + s₀ * Q) :=
        mul_le_mul_of_nonneg_left htot' hw0
    _ = 6 * holderGradOn S X₄ n U βd H' * (s₀ ^ (-βd) * s₀ ^ βd) + (s₀ ^ (-βd) * s₀) * Q := by ring
    _ ≤ 6 * holderGradOn S X₄ n U βd H' * 1 + 1 * Q := by
        rw [hsβ]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hws hQ0)
    _ = _ := by rw [hQ]; ring

end RetainedSmallField
end CoreLean

end
