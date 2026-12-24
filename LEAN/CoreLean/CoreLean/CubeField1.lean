module

public import CoreLean.DT3
public import CoreLean.SS4a

@[expose] public section

/-! # `lem:cube-field`: the field `ζ𝓗` at a complex configuration

BALABAN_CORE.tex (`959793639893`), proof of `lem:cube-field`, "The field `𝓗' ≔ ζ𝓗`": "The computation of the proof of
Corollary `cor:direct-terms`, which we repeat for the covariant differences of `𝐔` … so that `a_n‖𝓗'‖_∞ ⩽ η` and
`a_n²‖∇_𝐔𝓗'‖_∞ ⩽ (1 + c_ζ)η`. For sites `x ≠ x'` of `□^{∼4}` with `ϱ ≔ |x − x'|₁/a_n ⩽ 1` and a shortest path `γ`
between them, the transports `Ad_{𝐔(b)}` change the operator norm by a factor of at most `2`, so that
`‖Ad_{𝐔(γ)}𝓗_ν(x') − 𝓗_ν(x)‖ ⩽ 2|x − x'|₁‖∇_𝐔𝓗‖_∞`, and the four terms … contribute at most `ηϱ^{β_d}`, `c_ζηϱ`,
`2c_ζηϱ`, and `c_ζηϱ` … Hence `𝓗'` satisfies `eq:cube-field` with `(1 + 5c_ζ)η`."

The configuration `𝐔` is complex; in place of the unitarity of `cor:direct-terms` (`path_difference_le`,
`zeta_field_bounds`) the transports along the paths of at most `L^j` bonds of `X` change the operator norm by at most a
factor `K ⩾ 1` (the core's `2`). Then the transported difference along a path is at most `K²a₀|γ|‖∇_𝐔z‖_{∞,X}`
(`path_difference_le_K`: `K` for the initial segments, `K` for the reversed bonds), and `ζ𝓗` satisfies the bounds with
`(1 + (2 + K²)c_ζ)h` (`zeta_field_bounds_K`).
* `hol_singleton`, `path_difference_le_K`, `zeta_field_bounds_K`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom}

omit [NeZero N] in
theorem hol_singleton {n : ℕ} [NeZero n] (U : Config N n) (b : Bond n) : U.hol [b] = U.val b := by
  simp [Config.hol]

omit [NeZero N] in
/-- **The covariant differences of a component of a `1`-form along a path, for transports bounded by `K`.** -/
theorem path_difference_le_K {X : Set (Tor (ellT S.L S.mT))} (U : Config N (SequenceAverages.N0 S))
    (z : Form1 N (SequenceAverages.N0 S)) {μ : Fin 4} {x : Site (SequenceAverages.N0 S)}
    {γ : List (Bond (SequenceAverages.N0 S))} (hγ : Transports.IsPath x γ) (hL : LadderIn (fineSet S X) (unit _ μ) γ)
    {K : ℝ} (hK1 : 1 ≤ K) (hpre : ∀ π, π <+: γ → ∀ Z : Mat, ‖Ad (U.hol π) Z‖ ≤ K * ‖Z‖)
    (hbd : ∀ b ∈ γ, ∀ Z : Mat, ‖Ad (U.val b) Z‖ ≤ K * ‖Z‖) :
    ‖Ad (U.hol γ) (z μ (Transports.pend x γ)) - z μ x‖ ≤ K ^ 2 * (a0 S * γ.length * supGradOn S X U z) := by
  have ha := a0_pos S
  have hSG : 0 ≤ supGradOn S X U z := supOn_nonneg fun _ => norm_nonneg _
  have hgrad : ∀ (κ : Fin 4) (w : Site (SequenceAverages.N0 S)), w ∈ fineSet S X → w + unit _ κ ∈ fineSet S X →
      w + unit _ μ ∈ fineSet S X → w + unit _ κ + unit _ μ ∈ fineSet S X →
      ‖Ad (U κ w) (z μ (w + unit _ κ)) - z μ w‖ ≤ a0 S * supGradOn S X U z := fun κ w h1 h2 h3 h4 => by
    have hg : ‖Transports.gradU (aC S) U z (κ, μ) w‖ ≤ supGradOn S X U z :=
      le_supOn (P := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) =>
        PlaqIn (fineSet S X) q.1 q.2.1 q.2.2) (f := fun q => ‖Transports.gradU (aC S) U z (q.1, q.2.1) q.2.2‖)
        (a := (κ, μ, w)) ⟨h1, h2, h3, h4⟩
    have e : ‖Ad (U κ w) (z μ (w + unit _ κ)) - z μ w‖ = a0 S * ‖Transports.gradU (aC S) U z (κ, μ) w‖ := by
      show _ = a0 S * ‖(aC S)⁻¹ • (Ad (U κ w) (z μ (w + unit _ κ)) - z μ w)‖
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le, mul_inv_cancel_left₀ ha.ne']
    rw [e]
    exact mul_le_mul_of_nonneg_left hg ha.le
  have hbond : ∀ b ∈ γ, ‖Transports.bondDiff U (z μ) b‖ ≤ K * (a0 S * supGradOn S X U z) := by
    intro b hb
    have hbK := hbd b hb
    obtain ⟨hs1, hp1, hs2, hp2⟩ := hL b hb
    obtain ⟨y, κ, s⟩ := b
    cases s
    · -- a negative bond: `b⁺ = y − e_κ`, `𝐔(b) = 𝐔(y − e_κ, y)^{−1}`
      have hpl : Bond.plus ⟨y, κ, false⟩ = y - unit _ κ := by simp [Bond.plus]
      rw [hpl] at hp1 hp2
      have hy : y - unit _ κ + unit _ κ = y := sub_add_cancel _ _
      have hval : U.val ⟨y, κ, false⟩ = (U κ (y - unit _ κ))⁻¹ := by
        simp [Config.val]
      have e : Transports.bondDiff U (z μ) ⟨y, κ, false⟩ =
          -Ad ((U κ (y - unit _ κ))⁻¹) (Ad (U κ (y - unit _ κ)) (z μ (y - unit _ κ + unit _ κ)) -
            z μ (y - unit _ κ)) := by
        simp only [Transports.bondDiff, Config.val, Bool.false_eq_true, ↓reduceIte, hpl, hy, Ad_sub,
          ← Ad_mul, inv_mul_cancel, Ad_one]
        abel
      rw [e, norm_neg, ← hval]
      refine (hbK _).trans (mul_le_mul_of_nonneg_left ?_ (by linarith only [hK1]))
      refine hgrad κ (y - unit _ κ) hp1 (by rw [hy]; exact hs1) hp2 ?_
      rw [hy]; exact hs2
    · have hpl : Bond.plus ⟨y, κ, true⟩ = y + unit _ κ := by simp [Bond.plus]
      rw [hpl] at hp1 hp2
      have e : Transports.bondDiff U (z μ) ⟨y, κ, true⟩ = Ad (U κ y) (z μ (y + unit _ κ)) - z μ y := by
        simp [Transports.bondDiff, Config.val, hpl]
      rw [e]
      have := hgrad κ y hs1 hp1 hs2 hp2
      have h0 : 0 ≤ a0 S * supGradOn S X U z := mul_nonneg ha.le hSG
      exact this.trans (le_mul_of_one_le_left h0 hK1)
  have htel := Transports.telescope_le U (z μ) (C := K) γ x 1 hγ fun π hπ Z => by
    rw [Ad_one]; exact hpre π hπ Z
  rw [Ad_one] at htel
  refine htel.trans ?_
  have hsum := List.sum_le_length_nsmul (γ.map fun b => ‖Transports.bondDiff U (z μ) b‖)
    (K * (a0 S * supGradOn S X U z)) (fun t ht => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ht
      exact hbond b hb)
  rw [List.length_map, nsmul_eq_mul] at hsum
  have hK0 : 0 ≤ K := by linarith only [hK1]
  have := mul_le_mul_of_nonneg_left hsum hK0
  have e : K * ((γ.length : ℝ) * (K * (a0 S * supGradOn S X U z))) =
      K ^ 2 * (a0 S * γ.length * supGradOn S X U z) := by ring
  linarith only [this, e]

omit [NeZero N] in
/-- **The bounds of `ζ𝓗` at a configuration whose transports change the norm by at most `K`**:
`a_j‖ζ𝓗‖_{∞,X} ⩽ h`, `a_j²‖∇_U(ζ𝓗)‖_{∞,X} ⩽ (1 + c)h`, `a_j²‖∇_U(ζ𝓗)‖^{(j)}_{β_d,X} ⩽ (1 + (2 + K²)c)h`. -/
theorem zeta_field_bounds_K {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} (hjk : j ≤ S.k)
    {U : Config N (SequenceAverages.N0 S)} {K : ℝ} (hK1 : 1 ≤ K)
    (hT : ∀ (x : Site (SequenceAverages.N0 S)) (γ : List (Bond (SequenceAverages.N0 S))), Transports.IsPath x γ →
      (∀ b ∈ γ, b.site ∈ fineSet S X ∧ b.plus ∈ fineSet S X) → γ.length ≤ S.L ^ j →
      ∀ Z : Mat, ‖Ad (U.hol γ) Z‖ ≤ K * ‖Z‖)
    {βd h c : ℝ} (hβ1 : βd ≤ 1) (hc : 0 ≤ c) {H : Form1 N (SequenceAverages.N0 S)}
    {ζ : Site (SequenceAverages.N0 S) → ℝ} (hH : FieldBounds S X j U βd h H) (hζ : ZetaBounds S X j c ζ) :
    sp S.L S.k j * sup1On S X (zetaField S ζ H) ≤ h ∧
      sp S.L S.k j ^ 2 * supGradOn S X U (zetaField S ζ H) ≤ (1 + c) * h ∧
      sp S.L S.k j ^ 2 * holderGradOn S X j U βd (zetaField S ζ H) ≤ (1 + (2 + K ^ 2) * c) * h := by
  have ha := a0_pos S
  have hs := Lattices.sp_pos (k := S.k) S.Lpos j
  have hLr : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos hLr j
  have haLj : a0 S * (S.L : ℝ) ^ j = sp S.L S.k j := by simp only [sp, a0]; ring
  have nsm : ∀ (r : ℝ) (M : Mat), ‖((r : ℝ) : ℂ) • M‖ = |r| * ‖M‖ := fun r M => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hS1 : 0 ≤ sup1On S X H := supOn_nonneg fun _ => norm_nonneg _
  have hSG : 0 ≤ supGradOn S X U H := supOn_nonneg fun _ => norm_nonneg _
  have hh0 : 0 ≤ h := (mul_nonneg hs.le hS1).trans hH.sup
  have hK0 : 0 ≤ K := by linarith only [hK1]
  have hsupH : ∀ ν x, x ∈ bondsOf (fineSet S X) ν → ‖H ν x‖ ≤ sup1On S X H := fun ν x hx =>
    le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S X) q.1)
      (f := fun q => ‖H q.1 q.2‖) (a := (ν, x)) hx
  have hgradH : ∀ μ ν x, PlaqIn (fineSet S X) μ ν x →
      ‖Transports.gradU (aC S) U H (μ, ν) x‖ ≤ supGradOn S X U H := fun μ ν x hx =>
    le_supOn (P := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) => PlaqIn (fineSet S X) q.1 q.2.1 q.2.2)
      (f := fun q => ‖Transports.gradU (aC S) U H (q.1, q.2.1) q.2.2‖) (a := (μ, ν, x)) hx
  have hζ1 : ∀ x ∈ fineSet S X, |ζ x| ≤ 1 := fun x hx => by
    rw [abs_of_nonneg (hζ.range x hx).1]; exact (hζ.range x hx).2
  have hc0 : 0 ≤ c / sp S.L S.k j := div_nonneg hc hs.le
  have hSGh : supGradOn S X U H ≤ h / sp S.L S.k j ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]; exact hH.grad
  have hHGh : holderGradOn S X j U βd H ≤ h / sp S.L S.k j ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]; exact hH.holder
  have hS1h : sup1On S X H / sp S.L S.k j ≤ h / sp S.L S.k j ^ 2 := by
    rw [div_le_div_iff₀ hs (by positivity)]
    have e : sup1On S X H * sp S.L S.k j ^ 2 = sp S.L S.k j * (sp S.L S.k j * sup1On S X H) := by ring
    rw [e, mul_comm h]; exact mul_le_mul_of_nonneg_left hH.sup hs.le
  refine ⟨?_, ?_, ?_⟩
  · -- the sup norm
    have hle : sup1On S X (zetaField S ζ H) ≤ sup1On S X H := by
      refine (supOn_le_iff hS1).2 fun q hq => ?_
      show ‖((ζ q.2 : ℝ) : ℂ) • H q.1 q.2‖ ≤ _
      rw [nsm]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hζ1 _ hq.1)).trans (hsupH q.1 q.2 hq)
    exact (mul_le_mul_of_nonneg_left hle hs.le).trans hH.sup
  · -- the gradient
    have hle : supGradOn S X U (zetaField S ζ H) ≤ supGradOn S X U H + c / sp S.L S.k j * sup1On S X H := by
      refine (supOn_le_iff (add_nonneg hSG (mul_nonneg hc0 hS1))).2 fun q hq => ?_
      obtain ⟨μ, ν, x⟩ := q
      obtain ⟨x0, x1, x2, x3⟩ := hq
      show ‖Transports.gradU (aC S) U (zetaField S ζ H) (μ, ν) x‖ ≤ _
      rw [gradU_zeta]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [nsm]
        exact mul_le_of_le_one_left (norm_nonneg _) (hζ1 _ x1) |>.trans (hgradH μ ν x ⟨x0, x1, x2, x3⟩)
      · rw [nsm]
        exact mul_le_mul (hζ.dsup μ x x0 x1) (hsupH ν x ⟨x0, x2⟩) (norm_nonneg _) hc0
    have e : sp S.L S.k j ^ 2 * (supGradOn S X U H + c / sp S.L S.k j * sup1On S X H) =
        sp S.L S.k j ^ 2 * supGradOn S X U H + c * (sp S.L S.k j * sup1On S X H) := by
      field_simp
    have k1 := mul_le_mul_of_nonneg_left hle (sq_nonneg (sp S.L S.k j))
    have k2 := mul_le_mul_of_nonneg_left hH.sup hc
    linarith only [k1, k2, e, hH.grad]
  · -- the Hölder number
    have hB0 : 0 ≤ (1 + (2 + K ^ 2) * c) * h / sp S.L S.k j ^ 2 := by positivity
    have hle : holderGradOn S X j U βd (zetaField S ζ H) ≤ (1 + (2 + K ^ 2) * c) * h / sp S.L S.k j ^ 2 := by
      refine (holderNormOn_le_iff hB0).2 fun i x x' γ hbox hne hd hγ => ?_
      obtain ⟨μ, ν⟩ := i
      have hn := fourD1_lt S hjk hd
      have hO := squareOffsets_nonempty μ ν
      have h0 : (0 : Fin 4 → ℤ) ∈ squareOffsets μ ν := by simp [squareOffsets]
      have hoμ : (Pi.single μ 1 : Fin 4 → ℤ) ∈ squareOffsets μ ν := by simp [squareOffsets]
      have hoν : (Pi.single ν 1 : Fin 4 → ℤ) ∈ squareOffsets μ ν := by simp [squareOffsets]
      have hoμν : (Pi.single μ 1 + Pi.single ν 1 : Fin 4 → ℤ) ∈ squareOffsets μ ν := by simp [squareOffsets]
      have uμν : (fun κ => ((((Pi.single μ 1 + Pi.single ν 1 : Fin 4 → ℤ)) κ : ℤ) :
          ZMod (SequenceAverages.N0 S))) = unit _ μ + unit _ ν := by
        rw [← unit_eq_single, ← unit_eq_single]; funext κ; simp
      have Lν := ladderIn_of_pairBox S hO h0 hoν hγ hn hbox
      rw [unit_eq_single] at Lν
      have hpx : Blocks.d1 x x + Blocks.d1 x x' = Blocks.d1 x x' := by rw [Transports.d1_self, zero_add]
      have hpx' : Blocks.d1 x x' + Blocks.d1 x' x' = Blocks.d1 x x' := by rw [Transports.d1_self, add_zero]
      have off : ∀ p, Blocks.d1 x p + Blocks.d1 p x' = Blocks.d1 x x' →
          p ∈ fineSet S X ∧ p + unit _ μ ∈ fineSet S X ∧ p + unit _ ν ∈ fineSet S X ∧
            p + unit _ μ + unit _ ν ∈ fineSet S X := fun p hp => by
        have a0' := pairBox_offset S hO h0 hp hn
        have a1 := pairBox_offset S hO hoμ hp hn
        have a2 := pairBox_offset S hO hoν hp hn
        have a3 := pairBox_offset S hO hoμν hp hn
        rw [unit_eq_single] at a1 a2
        rw [uμν, ← add_assoc] at a3
        have e0 : (p + fun κ => (((0 : Fin 4 → ℤ) κ : ℤ) : ZMod (SequenceAverages.N0 S))) = p := by
          funext κ; simp
        rw [e0] at a0'
        exact ⟨hbox a0', hbox a1, hbox a2, hbox a3⟩
      obtain ⟨x0, x1, x2, x3⟩ := off x hpx
      obtain ⟨y0, y1, -, -⟩ := off x' hpx'
      -- the transports along `γ` and its initial segments
      have hlenγ : γ.length ≤ S.L ^ j := by rw [hγ.2.2]; exact hd
      have hγX : ∀ b ∈ γ, b.site ∈ fineSet S X ∧ b.plus ∈ fineSet S X := fun b hb =>
        ⟨(Lν b hb).1, (Lν b hb).2.1⟩
      have hpre : ∀ π, π <+: γ → ∀ Z : Mat, ‖Ad (U.hol π) Z‖ ≤ K * ‖Z‖ := fun π hπ Z => by
        obtain ⟨t, rfl⟩ := hπ
        have hp := (Transports.isPath_append.1 hγ.1).1
        refine hT x π hp (fun b hb => hγX b (List.mem_append_left _ hb)) ?_ Z
        refine le_trans ?_ hlenγ
        rw [List.length_append]; omega
      have hbd : ∀ b ∈ γ, ∀ Z : Mat, ‖Ad (U.val b) Z‖ ≤ K * ‖Z‖ := fun b hb Z => by
        rw [← hol_singleton]
        refine hT b.site [b] ⟨rfl, trivial⟩ (fun b' hb' => ?_) ?_ Z
        · rw [List.mem_singleton.1 hb']; exact hγX b hb
        · have := Nat.one_le_pow j S.L S.Lpos
          simpa using this
      have hpath := path_difference_le_K U H (μ := ν) hγ.1 Lν hK1 hpre hbd
      rw [hγ.2.1, hγ.2.2] at hpath
      -- the Hölder term of `∇_U𝓗`
      have T1 : ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-βd) *
          ‖Ad (U.hol γ) (Transports.gradU (aC S) U H (μ, ν) x') - Transports.gradU (aC S) U H (μ, ν) x‖ ≤
          holderGradOn S X j U βd H :=
        (holderNormOn_le_iff (f := Transports.gradU (aC S) U H)
          (P := fun q x x' => pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ X)
          holderNormOn_nonneg).1 le_rfl (μ, ν) x x' γ hbox hne hd hγ
      -- the decomposition into four terms
      have hdec : Ad (U.hol γ) (Transports.gradU (aC S) U (zetaField S ζ H) (μ, ν) x') -
          Transports.gradU (aC S) U (zetaField S ζ H) (μ, ν) x =
          ((ζ (x' + unit _ μ) : ℝ) : ℂ) • (Ad (U.hol γ) (Transports.gradU (aC S) U H (μ, ν) x') -
            Transports.gradU (aC S) U H (μ, ν) x) +
          ((ζ (x' + unit _ μ) - ζ (x + unit _ μ) : ℝ) : ℂ) • Transports.gradU (aC S) U H (μ, ν) x +
          ((dZeta S ζ μ x' : ℝ) : ℂ) • (Ad (U.hol γ) (H ν x') - H ν x) +
          ((dZeta S ζ μ x' - dZeta S ζ μ x : ℝ) : ℂ) • H ν x := by
        rw [gradU_zeta, gradU_zeta]
        simp only [Ad_add, Ad_smul]
        push_cast
        module
      set s₀ : ℝ := (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j with hs₀
      have hd0 : (0 : ℝ) < (Blocks.d1 x x' : ℝ) := by exact_mod_cast Transports.d1_pos hne
      have hs₀0 : 0 < s₀ := div_pos hd0 hLj
      have hs₀1 : s₀ ≤ 1 := (div_le_one hLj).2 (by exact_mod_cast hd)
      have hlip := hζ.lip (x + unit _ μ) x1 (x' + unit _ μ) y1
      rw [WalkLocal.d1_add_add] at hlip
      have k1 : ‖((ζ (x' + unit _ μ) : ℝ) : ℂ) • (Ad (U.hol γ) (Transports.gradU (aC S) U H (μ, ν) x') -
          Transports.gradU (aC S) U H (μ, ν) x)‖ ≤
          ‖Ad (U.hol γ) (Transports.gradU (aC S) U H (μ, ν) x') - Transports.gradU (aC S) U H (μ, ν) x‖ := by
        rw [nsm]; exact mul_le_of_le_one_left (norm_nonneg _) (hζ1 _ y1)
      have k2 : ‖((ζ (x' + unit _ μ) - ζ (x + unit _ μ) : ℝ) : ℂ) • Transports.gradU (aC S) U H (μ, ν) x‖ ≤
          c * s₀ * supGradOn S X U H := by
        rw [nsm]
        exact mul_le_mul hlip (hgradH μ ν x ⟨x0, x1, x2, x3⟩) (norm_nonneg _) (mul_nonneg hc hs₀0.le)
      have k3 : ‖((dZeta S ζ μ x' : ℝ) : ℂ) • (Ad (U.hol γ) (H ν x') - H ν x)‖ ≤
          K ^ 2 * c * s₀ * supGradOn S X U H := by
        rw [nsm]
        have e : K ^ 2 * c * s₀ * supGradOn S X U H =
            c / sp S.L S.k j * (K ^ 2 * (a0 S * (Blocks.d1 x x' : ℝ) * supGradOn S X U H)) := by
          rw [hs₀, ← haLj]; field_simp
        rw [e]
        exact mul_le_mul (hζ.dsup μ x' y0 y1) hpath (norm_nonneg _) hc0
      have k4 : ‖((dZeta S ζ μ x' - dZeta S ζ μ x : ℝ) : ℂ) • H ν x‖ ≤
          c * s₀ / sp S.L S.k j * sup1On S X H := by
        rw [nsm]
        exact mul_le_mul (hζ.dlip μ x x' x0 x1 y0 y1) (hsupH ν x ⟨x0, x2⟩) (norm_nonneg _) (by positivity)
      have hD := norm_add₄_le.trans (add_le_add (add_le_add (add_le_add k1 k2) k3) k4)
      rw [← hdec] at hD
      have hw0 : 0 ≤ s₀ ^ (-βd) := Real.rpow_nonneg hs₀0.le _
      have hws : s₀ ^ (-βd) * s₀ ≤ 1 := by
        have e : s₀ ^ (-βd) * s₀ = s₀ ^ (-βd + 1) := by
          rw [Real.rpow_add hs₀0, Real.rpow_one]
        rw [e]; exact Real.rpow_le_one hs₀0.le hs₀1 (by linarith only [hβ1])
      set Kt : ℝ := (1 + K ^ 2) * c * supGradOn S X U H + c * (sup1On S X H / sp S.L S.k j) with hKt
      have hKt0 : 0 ≤ Kt := by positivity
      have hD' : ‖Ad (U.hol γ) (Transports.gradU (aC S) U (zetaField S ζ H) (μ, ν) x') -
          Transports.gradU (aC S) U (zetaField S ζ H) (μ, ν) x‖ ≤
          ‖Ad (U.hol γ) (Transports.gradU (aC S) U H (μ, ν) x') - Transports.gradU (aC S) U H (μ, ν) x‖ +
            s₀ * Kt := by
        have e : c * s₀ * supGradOn S X U H + K ^ 2 * c * s₀ * supGradOn S X U H +
            c * s₀ / sp S.L S.k j * sup1On S X H = s₀ * Kt := by
          rw [hKt]; field_simp
        linarith only [hD, e]
      have hKth : Kt ≤ (2 + K ^ 2) * c * (h / sp S.L S.k j ^ 2) := by
        have m1 := mul_le_mul_of_nonneg_left hSGh (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + K ^ 2) hc)
        have m2 := mul_le_mul_of_nonneg_left hS1h hc
        rw [hKt]; nlinarith only [m1, m2]
      calc s₀ ^ (-βd) * ‖Ad (U.hol γ) (Transports.gradU (aC S) U (zetaField S ζ H) (μ, ν) x') -
            Transports.gradU (aC S) U (zetaField S ζ H) (μ, ν) x‖
          ≤ s₀ ^ (-βd) * (‖Ad (U.hol γ) (Transports.gradU (aC S) U H (μ, ν) x') -
            Transports.gradU (aC S) U H (μ, ν) x‖ + s₀ * Kt) := mul_le_mul_of_nonneg_left hD' hw0
        _ = s₀ ^ (-βd) * ‖Ad (U.hol γ) (Transports.gradU (aC S) U H (μ, ν) x') -
            Transports.gradU (aC S) U H (μ, ν) x‖ + s₀ ^ (-βd) * s₀ * Kt := by ring
        _ ≤ holderGradOn S X j U βd H + 1 * Kt := add_le_add T1 (mul_le_mul_of_nonneg_right hws hKt0)
        _ ≤ (1 + (2 + K ^ 2) * c) * h / sp S.L S.k j ^ 2 := by
          have e : (1 + (2 + K ^ 2) * c) * h / sp S.L S.k j ^ 2 =
              h / sp S.L S.k j ^ 2 + (2 + K ^ 2) * c * (h / sp S.L S.k j ^ 2) := by ring
          rw [e]; linarith only [hHGh, hKth]
    calc sp S.L S.k j ^ 2 * holderGradOn S X j U βd (zetaField S ζ H)
        ≤ sp S.L S.k j ^ 2 * ((1 + (2 + K ^ 2) * c) * h / sp S.L S.k j ^ 2) :=
          mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      _ = (1 + (2 + K ^ 2) * c) * h := by field_simp

end RetainedSmallField
end CoreLean

end
