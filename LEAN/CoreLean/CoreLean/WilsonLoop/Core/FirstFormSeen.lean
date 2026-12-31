module

public import CoreLean.WilsonLoop.Core.AffineTermsSeen
public import CoreLean.WilsonLoop.Core.FirstFormBound
public import CoreLean.WilsonLoop.Core.FluctuationFieldBound

/-!
# The first form at the affine form, seen from the site

The fourth term of the response to the affine form `g` of a field at a site `x` is `𝒞Δ'_π g` (Core,
`eq:affine-terms`, "The form `Δ'_π`"). The current of the base enters as `D^*K + p`. With `q = b(x)/a(x)`, the
Hölder norm of `K` has the factor `q` and occurs with the gauge function of `g` only, which has the factor `q²`; the
values of `K` and `p` have the factor `q²` and occur with the field norm of `g`, which has the factor `q`. So the
term has the factor `q³`, as the first three.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.landauValueNorm_le_of_seen`: the value norm of a function seen from `x`.
* `CoreLean.WilsonLoop.LocalisedSetting.IsAffineFormAt.landauFieldNorm_piF1_le`: the field norm of `g`, cut off
  at `Y`.
* `CoreLean.WilsonLoop.LocalisedSetting.IsAffineFormAt.holder_gaugeFunction_le`: the gauge function of `g`.
* `CoreLean.WilsonLoop.LocalisedSetting.IsAffineFormAt.remainder_firstForm_le`: the fourth term.

## References

* Core, `lem:collar-response`, `eq:affine-terms`, `eq:affine-gauge-function`, `eq:first-form-terms`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports WalkLocal SFBounds SequenceOperators Lattices SequenceIndex SequenceAverages PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {R R' : ℕ} [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {hG : G.LieInput} {e₁ : ℕ} {he₁ : e₁ ≤ e'}

local notation "logM" => (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ))

/-- **The value norm of a function which is seen from the site `x`**, on the lattice of the operators. -/
theorem LocalisedSetting.landauValueNorm_le_of_seen {ι : Type*} [Nonempty ι] (𝔖 : LocalisedSetting he R he' R')
    {S₁ : SeqDom} (hS₁ : S₁ = (𝔖.D'.reblock e₁ he₁).toSeqDom) (hn : S.size = SequenceAverages.N0 S₁)
    (hRM' : S.L ≤ R' * S.L ^ e') {x : Site S.size} {y : Bp S₁}
    (hy : y.1 = SmallFieldBlocks.bc S₁.toDomSeq (x.cast hn)) {r κ m : ℝ} (hκ : 0 ≤ κ) (hκr : κ ≤ r)
    (hm : 0 ≤ m) (k : ℕ) {f : ι → Site (SequenceAverages.N0 S₁) → Matrix (Fin N) (Fin N) ℂ}
    (hf : ∀ i (z : Site S.size), 𝔖.D'.spacingAt z ^ k * ‖f i (z.cast hn)‖ ≤
      m * Real.exp (κ * 𝔖.D'.siteDist x z)) :
    landauValueNorm (WalkFamilies.pfWeight S₁ r y) (-(k : ℝ)) f ≤ Real.exp (κ * (8 * S.L)) * m := by
  subst hS₁
  have hRM₁ : (((𝔖.D'.reblock e₁ he₁).toSeqDom.L : ℕ) : ℝ) ≤
      (((𝔖.D'.reblock e₁ he₁).toSeqDom.R * (𝔖.D'.reblock e₁ he₁).toSeqDom.L ^
        (𝔖.D'.reblock e₁ he₁).toSeqDom.mM : ℕ) : ℝ) := by
    have h₁ : (𝔖.D'.reblock e₁ he₁).toSeqDom.R * (𝔖.D'.reblock e₁ he₁).toSeqDom.L ^
        (𝔖.D'.reblock e₁ he₁).toSeqDom.mM = R' * S.L ^ e' := DomainSeq.reblock_mul_pow S he₁ R'
    rw [h₁]; exact_mod_cast hRM'
  have hyx : y = ⟨SmallFieldBlocks.bc (𝔖.D'.reblock e₁ he₁).toSeqDom.toDomSeq (x.cast hn),
    SFBounds.bc_mem_detB (𝔖.D'.reblock e₁ he₁).toSeqDom (x.cast hn)⟩ := Subtype.ext hy
  rw [hyx]
  refine landauValueNorm_pfWeight_le (S := (𝔖.D'.reblock e₁ he₁).toSeqDom) hRM₁ hκ hκr hm k (x.cast hn)
    fun i z ↦ ?_
  obtain ⟨z, rfl⟩ : ∃ z₀ : Site S.size, z₀.cast hn = z := ⟨Site.cast hn.symm z, Site.cast_cast_symm _ _⟩
  rw [← DomainSeq.spacingAt_eq_vectorBlockSpacing, DomainSeq.dF_reblock_cast]
  exact hf i z

section Cast

variable {n n' : ℕ} (h : n = n') (a : ℂ) (V : Config N n) (g : Form1 N n) (κ ν : Fin 4) (z : Site n)

omit [NeZero N] in
private theorem Dfw_cast_apply : Dfw a (V.cast h) ν ((g.cast h) κ) (z.cast h) = Dfw a V ν (g κ) z := by
  subst h; rfl

omit [NeZero N] in
private theorem Ds1_cast_apply : Ds1 a (V.cast h) (g.cast h) (z.cast h) = Ds1 a V g z := by
  subst h; rfl

end Cast

namespace LocalisedSetting.IsAffineFormAt

variable {L : ℕ} {C : BaseConstants N L} {βd t τ T δ α₁ β γ : ℝ} {U : SupportField G 𝔖.X}
  {W : Config N S.size} {A c g : Form1 N S.size} {x : Site S.size} {S₁ : SeqDom}
  {ΩD : Set (Tor (ellT S₁.L S₁.mT))} {U' V' : Config N (SequenceAverages.N0 S₁)}
  {X' J' g' : Form1 N (SequenceAverages.N0 S₁)} {y : Bp S₁}

/-- **The divergence of the affine form at a base**: `a²‖D^*_V g‖ ≤ 560T`. -/
theorem norm_Ds1_cutConfig_le (hg : 𝔖.IsAffineFormAt G (U.extend 1).toConfig c x T g) (hRM : S.L ≤ R * S.L ^ e)
    (h6 : 6 ≤ S.L ^ 𝔖.D.toDomSeq.sc x) (hT : 0 ≤ T) (hτ : 0 ≤ τ) (hτL : (S.L : ℝ) ^ 2 * τ ≤ 1 / 32)
    (hW : IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig A W) (z : Site S.size) :
    𝔖.D.spacingAt x ^ 2 * ‖Ds1 (S.spacing 0 : ℂ) (𝔖.cutConfig (U.extend 1).toConfig A) g z‖ ≤ 560 * T := by
  have ha := 𝔖.D.spacingAt_pos x
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hτ₁ : τ ≤ 1 / 32 := (le_mul_of_one_le_left hτ (one_le_pow₀ hL)).trans hτL
  have hterm : ∀ μ : Fin 4, 𝔖.D.spacingAt x ^ 2 * ‖Dbw (S.spacing 0 : ℂ)
      (𝔖.cutConfig (U.extend 1).toConfig A) μ (g μ) z‖ ≤ 140 * T := fun μ ↦ by
    have hval : (𝔖.cutConfig (U.extend 1).toConfig A).val ⟨z, μ, false⟩ =
      (𝔖.cutConfig (U.extend 1).toConfig A μ (z - unit S.size μ))⁻¹ := by simp [Config.val]
    rw [Dbw_eq_neg_Ad_Dfw, norm_neg, hval]
    have h₁ := (hW.norm_Ad_cutConfig_le (U.extend 1).isGField_toConfig hτ₁ μ (z - unit S.size μ)
      (Dfw (S.spacing 0 : ℂ) (𝔖.cutConfig (U.extend 1).toConfig A) μ (g μ) (z - unit S.size μ))).2
    have h₂ := hg.norm_Dfw_cutConfig_le hRM h6 hT hτ hτL (U.extend 1).isGField_toConfig hW μ μ
      (z - unit S.size μ)
    have h₃ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (𝔖.D.spacingAt x))
    linarith only [h₂, h₃]
  have h₁ : Ds1 (S.spacing 0 : ℂ) (𝔖.cutConfig (U.extend 1).toConfig A) g z =
    ∑ μ, Dbw (S.spacing 0 : ℂ) (𝔖.cutConfig (U.extend 1).toConfig A) μ (g μ) z := rfl
  rw [h₁]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sq_nonneg _)).trans ?_
  rw [Fin.sum_univ_four]
  linarith only [hterm 0, hterm 1, hterm 2, hterm 3]

/-- **The field norm of the affine form, cut off at `Y`**: it has the factor `b/a`. At the edge of `Y` the form jumps,
but there the spacing is `a₀`. -/
theorem landauFieldNorm_piF1_le (hg : 𝔖.IsAffineFormAt G (U.extend 1).toConfig c x T g)
    (hS₁ : S₁ = (𝔖.D'.reblock e₁ he₁).toSeqDom) (hn : S.size = SequenceAverages.N0 S₁)
    (hΩ : ∀ z : Site S.size, z.cast hn ∈ S₁.ef ⁻¹' ΩD ↔ z ∈ 𝔖.Y)
    (hV' : V' = (𝔖.cutConfig (U.extend 1).toConfig A).cast hn) (hg' : g' = g.cast hn)
    (hy : y.1 = SmallFieldBlocks.bc S₁.toDomSeq (x.cast hn)) (hRM : S.L ≤ R * S.L ^ e)
    (hRM' : S.L ≤ R' * S.L ^ e') (hcol : 𝔖.D'.HasCollar 𝔖.Y) (hδ : 0 ≤ δ)
    (hlog' : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e')) (h6 : 6 ≤ S.L ^ 𝔖.D.toDomSeq.sc x) (hT : 0 ≤ T)
    (hτ : 0 ≤ τ) (hτL : (S.L : ℝ) ^ 2 * τ ≤ 1 / 32) (hW : IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig A W) :
    landauFieldNorm V' (WalkFamilies.pfWeight S₁ (3 * δ / 4) y) (piF1 hG (S₁.ef ⁻¹' ΩD) g') ≤
      Real.exp (δ / 4 * (8 * S.L)) *
        (100 * (S.L : ℝ) ^ 2 * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) * T) := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have ha := 𝔖.D.spacingAt_pos x
  have hb := 𝔖.D'.spacingAt_pos x
  have h₀ := S.spacing_pos 0
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x := ⟨_, rfl⟩
  have hq₀ : 0 ≤ q := by rw [hq]; positivity
  have hq₁ : q ≤ 1 := by rw [hq]; exact (div_le_one ha).2 (𝔖.spacingAt_le x)
  rw [← hq]
  have hglie : ∀ μ z, g' μ z ∈ G.lieC := fun μ z ↦ by
    obtain ⟨z, rfl⟩ : ∃ z₀ : Site S.size, z₀.cast hn = z := ⟨Site.cast hn.symm z, Site.cast_cast_symm _ _⟩
    rw [hg', Form1.cast_apply_cast]; exact hg.mem_lieC μ z
  -- the cut-off form
  have hP : ∀ (κ : Fin 4) (z : Site S.size), z ∈ 𝔖.Y → z + unit S.size κ ∈ 𝔖.Y →
      piF1 hG (S₁.ef ⁻¹' ΩD) g' κ (z.cast hn) = g κ z := fun κ z h₁ h₂ ↦ by
    rw [SFBounds.piF1_apply_mem S₁ hG g' ((hΩ z).2 h₁)
      (by rw [← Site.cast_add_unit]; exact (hΩ _).2 h₂), RelativeAverage.piProj_self hG (hglie κ _), hg',
      Form1.cast_apply_cast]
  have hPn : ∀ (κ : Fin 4) (z : Site S.size), ‖piF1 hG (S₁.ef ⁻¹' ΩD) g' κ (z.cast hn)‖ ≤
      10 * T / 𝔖.D.spacingAt x := fun κ z ↦ by
    have h₁ : ‖g κ z‖ ≤ 10 * T / 𝔖.D.spacingAt x := by rw [le_div_iff₀' ha]; exact hg.norm_le κ z
    by_cases h₂ : z ∈ 𝔖.Y ∧ z + unit S.size κ ∈ 𝔖.Y
    · rw [hP κ z h₂.1 h₂.2]; exact h₁
    · have h₃ : piF1 hG (S₁.ef ⁻¹' ΩD) g' κ (z.cast hn) = 0 := by
        have h₄ : ¬(z.cast hn ∈ S₁.ef ⁻¹' ΩD ∧ z.cast hn + unit _ κ ∈ S₁.ef ⁻¹' ΩD) := fun h₄ ↦
          h₂ ⟨(hΩ z).1 h₄.1, (hΩ _).1 (by rw [Site.cast_add_unit]; exact h₄.2)⟩
        rw [not_and_or] at h₄
        have h₅ : z.cast hn ∉ bondsOf (S₁.ef ⁻¹' ΩD) κ := fun h₆ ↦ h₄.elim (fun h ↦ h h₆.1) fun h ↦ h h₆.2
        exact Set.indicator_of_notMem (s := bondsOf (S₁.ef ⁻¹' ΩD) κ) h₅ (fun v ↦ piProj hG (g' κ v))
      rw [h₃, norm_zero]; positivity
  -- the growth of the spacing
  have hgrow : ∀ z, 𝔖.D'.spacingAt z ≤ S.L * Real.exp (δ / 4 * 𝔖.D'.siteDist x z) * 𝔖.D'.spacingAt x ∧
      𝔖.D'.spacingAt z ^ 2 ≤ (S.L : ℝ) ^ 2 * Real.exp (δ / 4 * 𝔖.D'.siteDist x z) * 𝔖.D'.spacingAt x ^ 2 :=
    fun z ↦ by
      have h₁ := LocalisedSetting.spacingAt_le_mul_exp (𝔖 := 𝔖) (δ := δ) hlog' x z
      have hd := mul_nonneg hδ (𝔖.D'.siteDist_nonneg x z)
      constructor
      · refine h₁.trans ?_
        have h₂ : Real.exp (δ / 8 * 𝔖.D'.siteDist x z) ≤ Real.exp (δ / 4 * 𝔖.D'.siteDist x z) :=
          Real.exp_le_exp.2 (by linarith only [hd])
        gcongr
      · have h₂ : Real.exp (δ / 4 * 𝔖.D'.siteDist x z) = Real.exp (δ / 8 * 𝔖.D'.siteDist x z) ^ 2 := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        refine (pow_le_pow_left₀ (𝔖.D'.spacingAt_pos z).le h₁ 2).trans_eq ?_
        rw [h₂]; ring
  have hM : 0 ≤ 100 * (S.L : ℝ) ^ 2 * q * T := by positivity
  unfold landauFieldNorm
  refine max_le ?_ ?_
  · have key := landauValueNorm_le_of_seen 𝔖 hS₁ hn hRM' hy (r := 3 * δ / 4) (κ := δ / 4) (by positivity)
      (by linarith only [hδ]) hM 1 (f := piF1 hG (S₁.ef ⁻¹' ΩD) g') fun κ z ↦ by
        rw [pow_one]
        refine (mul_le_mul (hgrow z).1 (hPn κ z) (norm_nonneg _) (by positivity)).trans ?_
        have h₁ : S.L * Real.exp (δ / 4 * 𝔖.D'.siteDist x z) * 𝔖.D'.spacingAt x * (10 * T / 𝔖.D.spacingAt x) =
            10 * S.L * q * T * Real.exp (δ / 4 * 𝔖.D'.siteDist x z) := by rw [hq]; field_simp
        rw [h₁]
        have h₂ : (S.L : ℝ) ≤ (S.L : ℝ) ^ 2 := le_self_pow₀ hL two_ne_zero
        gcongr
        norm_num
    rwa [Nat.cast_one] at key
  · have key := landauValueNorm_le_of_seen 𝔖 hS₁ hn hRM' hy (r := 3 * δ / 4) (κ := δ / 4) (by positivity)
      (by linarith only [hδ]) hM 2
      (f := fun i : Fin 4 × Fin 4 ↦ Dfw (PairConcrete.aC S₁) V' i.1 (piF1 hG (S₁.ef ⁻¹' ΩD) g' i.2))
      fun i z ↦ by
        have hE₁ : 1 ≤ Real.exp (δ / 4 * 𝔖.D'.siteDist x z) :=
          Real.one_le_exp (mul_nonneg (by positivity) (𝔖.D'.siteDist_nonneg x z))
        have hDfw : Dfw (PairConcrete.aC S₁) V' i.1 (piF1 hG (S₁.ef ⁻¹' ΩD) g' i.2) (z.cast hn) =
            (S.spacing 0 : ℂ)⁻¹ • (Ad (𝔖.cutConfig (U.extend 1).toConfig A i.1 z)
              (piF1 hG (S₁.ef ⁻¹' ΩD) g' i.2 ((z + unit S.size i.1).cast hn)) -
                piF1 hG (S₁.ef ⁻¹' ΩD) g' i.2 (z.cast hn)) := by
          unfold Dfw
          rw [LocalisedSetting.aC_eq hS₁, hV', Config.cast_apply_cast, Site.cast_add_unit]
        by_cases hz : z ∈ 𝔖.D'.Ω 1
        · -- the bonds lie in `Y`
          have h3 := S.three_le_L
          have h₁ := dinf_add_unit z i.1
          have h₂ := dinf_add_unit z i.2
          have h₃ := dinf_add_unit (z + unit S.size i.1) i.2
          have h₄ := dinf_triangle (z + unit S.size i.1 + unit S.size i.2) (z + unit S.size i.1) z
          have m₀ : z ∈ 𝔖.Y := hcol z z hz (by simp)
          have m₁ : z + unit S.size i.1 ∈ 𝔖.Y := hcol _ z hz (by omega)
          have m₂ : z + unit S.size i.2 ∈ 𝔖.Y := hcol _ z hz (by omega)
          have m₃ : z + unit S.size i.1 + unit S.size i.2 ∈ 𝔖.Y := hcol _ z hz (by omega)
          rw [hDfw, hP i.2 z m₀ m₂, hP i.2 (z + unit S.size i.1) m₁ m₃]
          have h₅ : ‖Dfw (S.spacing 0 : ℂ) (𝔖.cutConfig (U.extend 1).toConfig A) i.1 (g i.2) z‖ ≤
              70 * T / 𝔖.D.spacingAt x ^ 2 := by
            rw [le_div_iff₀' (pow_pos ha 2)]
            exact hg.norm_Dfw_cutConfig_le hRM h6 hT hτ hτL (U.extend 1).isGField_toConfig hW i.2 i.1 z
          refine (mul_le_mul (hgrow z).2 h₅ (norm_nonneg _) (by positivity)).trans ?_
          have h₆ : (S.L : ℝ) ^ 2 * Real.exp (δ / 4 * 𝔖.D'.siteDist x z) * 𝔖.D'.spacingAt x ^ 2 *
              (70 * T / 𝔖.D.spacingAt x ^ 2) =
              70 * (S.L : ℝ) ^ 2 * (q * q) * T * Real.exp (δ / 4 * 𝔖.D'.siteDist x z) := by
            rw [hq]; field_simp
          rw [h₆]
          have h₇ : q * q ≤ q := mul_le_of_le_one_left hq₀ hq₁
          gcongr
          norm_num
        · -- the spacing is `a₀`
          have hsc : 𝔖.D'.toDomSeq.sc z = 0 := by
            have h₁ := mt (𝔖.D'.toDomSeq.mem_iff z 1).2 hz
            omega
          have hbz : 𝔖.D'.spacingAt z = S.spacing 0 := by
            change S.spacing (𝔖.D'.toDomSeq.sc z) = _; rw [hsc]
          have hτ₁ : τ ≤ 1 / 32 := (le_mul_of_one_le_left hτ (one_le_pow₀ hL)).trans hτL
          have h₁ : ‖Dfw (PairConcrete.aC S₁) V' i.1 (piF1 hG (S₁.ef ⁻¹' ΩD) g' i.2) (z.cast hn)‖ ≤
              (S.spacing 0)⁻¹ * (3 * (10 * T / 𝔖.D.spacingAt x)) := by
            rw [hDfw, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h₀.le]
            refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (inv_nonneg.2 h₀.le)
            have h₂ := (hW.norm_Ad_cutConfig_le (U.extend 1).isGField_toConfig hτ₁ i.1 z
              (piF1 hG (S₁.ef ⁻¹' ΩD) g' i.2 ((z + unit S.size i.1).cast hn))).1
            linarith only [h₂, hPn i.2 z, hPn i.2 (z + unit S.size i.1)]
          rw [hbz]
          refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans ?_
          have h₂ : S.spacing 0 ^ 2 * ((S.spacing 0)⁻¹ * (3 * (10 * T / 𝔖.D.spacingAt x))) =
              30 * (S.spacing 0 / 𝔖.D.spacingAt x) * T := by field_simp; ring
          have h₃ : S.spacing 0 / 𝔖.D.spacingAt x ≤ q := by
            rw [hq]; exact div_le_div_of_nonneg_right (S.spacing_monotone (Nat.zero_le _)) ha.le
          rw [h₂]
          have h₄ : 30 * (S.spacing 0 / 𝔖.D.spacingAt x) * T ≤ 30 * q * T := by gcongr
          have h₅ : 30 * q * T ≤ 100 * (S.L : ℝ) ^ 2 * q * T := by
            have h₆ : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ hL
            have h₇ : 30 ≤ 100 * (S.L : ℝ) ^ 2 := by linarith only [h₆]
            gcongr
          exact (h₄.trans h₅).trans (le_mul_of_one_le_right hM hE₁)
    rwa [Nat.cast_ofNat] at key

/-- **The gauge function of the affine form** (Core, `eq:affine-gauge-function`), in the Hölder norm of the order `0`:
it has the factor `(b/a)²`. -/
theorem holder_gaugeFunction_le (hg : 𝔖.IsAffineFormAt G (U.extend 1).toConfig c x T g)
    (hS₁ : S₁ = (𝔖.D'.reblock e₁ he₁).toSeqDom) (hn : S.size = SequenceAverages.N0 S₁)
    (h : HasBaseOperators hG C S₁ ΩD U' X' J' α₁ β γ) (hU' : LatticeKappa.IsGField G U') (hβ : 0 < β)
    (hβ₁ : β < 1) (hwide : WideDom S₁ (S₁.ef ⁻¹' ΩD))
    (hV : AverageHolo.moveC U' (truncD S₁ (S₁.ef ⁻¹' ΩD) X') = V')
    (hV' : V' = (𝔖.cutConfig (U.extend 1).toConfig A).cast hn) (hg' : g' = g.cast hn)
    (hVmem : ∀ μ z, V' μ z ∈ G.complexified) (hy : y.1 = SmallFieldBlocks.bc S₁.toDomSeq (x.cast hn))
    (hRM : S.L ≤ R * S.L ^ e) (hRM' : S.L ≤ R' * S.L ^ e') (hδ : 0 ≤ δ) (hδr : 3 * δ / 4 ≤ C.P.rate / 8)
    (hlog' : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e')) (h6 : 6 ≤ S.L ^ 𝔖.D.toDomSeq.sc x) (hT : 0 ≤ T)
    (hτ : 0 ≤ τ) (hτL : (S.L : ℝ) ^ 2 * τ ≤ 1 / 32) (hW : IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig A W) :
    landauLocalHolderNorm V' (WalkFamilies.pfWeight S₁ (3 * δ / 4) y) β 0 (fun _ : Unit ↦
        dirichletGaugeFunction S₁ hG (⟨fun _ ↦ True, logM, V', J', 1, S₁.ef ⁻¹' ΩD⟩ : PairConcrete.Data S₁ N)
          (piF1 hG (S₁.ef ⁻¹' ΩD) g')) ≤
      4 * retainedHolderNeighbourConstant S₁ C.P.rate *
          retainedGlobalBoundConstant S₁ C.P.rate (C.P.coefficient N) *
        (1 + 4 * retainedHolderNeighbourConstant S₁ C.P.rate *
          retainedGlobalBoundConstant S₁ C.P.rate (C.P.coefficient N)) * (S.L : ℝ) ^ 4 *
        (Real.exp (δ / 4 * (8 * S.L)) *
          (560 * (S.L : ℝ) ^ 2 * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ 2 * T)) := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have ha := 𝔖.D.spacingAt_pos x
  have hb := 𝔖.D'.spacingAt_pos x
  have hL₁ : S₁.L = S.L := by rw [hS₁]; rfl
  have hglie : ∀ μ z, g' μ z ∈ G.lieC := fun μ z ↦ by
    obtain ⟨z, rfl⟩ : ∃ z₀ : Site S.size, z₀.cast hn = z := ⟨Site.cast hn.symm z, Site.cast_cast_symm _ _⟩
    rw [hg', Form1.cast_apply_cast]; exact hg.mem_lieC μ z
  have hdiv : ∀ z, Ds1 (PairConcrete.aC S₁) V' g' z ∈ G.lieC := fun z ↦
    (G.lieCSubmodule hG).sum_mem fun μ _ ↦ by
      have hval : V'.val ⟨z, μ, false⟩ = (V' μ (z - unit _ μ))⁻¹ := by simp [Config.val]
      rw [Dbw_eq_neg_Ad_Dfw, hval]
      exact (G.lieCSubmodule hG).neg_mem (GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem (hVmem μ _))
        ((G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem
          (GaugeGroup.Ad_mem_lieC hG (hVmem μ _) (hglie μ _)) (hglie μ _))))
  -- the source, cut off to the sites which `R` reads
  obtain ⟨f, hf⟩ : ∃ f : Form0 N (SequenceAverages.N0 S₁),
    f = innerCut0 S₁ (Ds1 (PairConcrete.aC S₁) V' g') := ⟨_, rfl⟩
  have hfn : ∀ z, f z = Ds1 (PairConcrete.aC S₁) V' g' z ∨ f z = 0 := fun z ↦ by
    rw [hf]; unfold innerCut0
    by_cases hz : z ∈ innerCutSites S₁
    · exact Or.inl (Set.indicator_of_mem hz _)
    · exact Or.inr (Set.indicator_of_notMem hz _)
  have hfLie : ∀ z, f z ∈ G.lieC := fun z ↦ by
    rcases hfn z with h₁ | h₁
    · rw [h₁]; exact hdiv z
    · rw [h₁]; exact (G.lieCSubmodule hG).zero_mem
  have hresp : HasResponseOperators hG ΩD V' J' := by rw [← hV]; exact h.response
  have hcut := RsD_divergence_cut hresp hwide hglie
  have hgf : dirichletGaugeFunction S₁ hG
      (⟨fun _ ↦ True, logM, V', J', 1, S₁.ef ⁻¹' ΩD⟩ : PairConcrete.Data S₁ N) (piF1 hG (S₁.ef ⁻¹' ΩD) g') =
      Gp S₁ hG (fun _ ↦ True) logM V' 1 (S₁.ef ⁻¹' ΩD) (RsD S₁ hG (fun _ ↦ True) logM V' 1 (S₁.ef ⁻¹' ΩD) f) := by
    rw [hf, ← hcut]; rfl
  -- its norm
  have hsrc : landauValueNorm (WalkFamilies.pfWeight S₁ (δ / 4) y) (-2) (fun _ : Unit ↦ f) ≤
      Real.exp (δ / 4 * (8 * S.L)) *
        (560 * (S.L : ℝ) ^ 2 * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ 2 * T) := by
    have key := landauValueNorm_le_of_seen 𝔖 hS₁ hn hRM' hy (r := δ / 4) (κ := δ / 4)
      (m := 560 * (S.L : ℝ) ^ 2 * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ 2 * T) (by positivity) le_rfl
      (by positivity) 2 (f := fun _ : Unit ↦ f) fun _ z ↦ by
        have h₁ : ‖f (z.cast hn)‖ ≤ 560 * T / 𝔖.D.spacingAt x ^ 2 := by
          rcases hfn (z.cast hn) with h₂ | h₂
          · rw [h₂, hV', hg', LocalisedSetting.aC_eq hS₁, Ds1_cast_apply, le_div_iff₀' (pow_pos ha 2)]
            exact hg.norm_Ds1_cutConfig_le hRM h6 hT hτ hτL hW z
          · rw [h₂, norm_zero]; positivity
        have h₂ := LocalisedSetting.spacingAt_le_mul_exp (𝔖 := 𝔖) (δ := δ) hlog' x z
        have h₃ : Real.exp (δ / 4 * 𝔖.D'.siteDist x z) = Real.exp (δ / 8 * 𝔖.D'.siteDist x z) ^ 2 := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        refine (mul_le_mul (pow_le_pow_left₀ (𝔖.D'.spacingAt_pos z).le h₂ 2) h₁ (norm_nonneg _)
          (by positivity)).trans_eq ?_
        rw [h₃, div_pow]; ring
    rwa [Nat.cast_ofNat] at key
  -- the growth of the spacing between blocks
  have hgrow : ∀ v w : Bp S₁, aB S₁ v ≤ (S.L : ℝ) * Real.exp (δ / 8 * dB S₁ v w) * aB S₁ w := by
    subst hS₁
    intro v w
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Site S.size, v₀.cast hn = v.1 := ⟨Site.cast hn.symm v.1, Site.cast_cast_symm _ _⟩
    obtain ⟨w₀, hw₀⟩ : ∃ w₀ : Site S.size, w₀.cast hn = w.1 := ⟨Site.cast hn.symm w.1, Site.cast_cast_symm _ _⟩
    have h₁ := LocalisedSetting.spacingAt_le_mul_exp (𝔖 := 𝔖) (δ := δ) hlog' w₀ v₀
    rw [𝔖.D'.siteDist_comm w₀ v₀] at h₁
    have h₂ : dB (𝔖.D'.reblock e₁ he₁).toSeqDom v w = 𝔖.D'.siteDist v₀ w₀ := by
      rw [← DomainSeq.dF_reblock_cast he₁ 𝔖.D' v₀ w₀, hv₀, hw₀]; rfl
    have h₃ : ∀ (u : Bp (𝔖.D'.reblock e₁ he₁).toSeqDom) (u₀ : Site S.size), u₀.cast hn = u.1 →
        𝔖.D'.spacingAt u₀ = SequenceAverages.a0 (𝔖.D'.reblock e₁ he₁).toSeqDom *
          aB (𝔖.D'.reblock e₁ he₁).toSeqDom u := fun u u₀ hu ↦ by
      have h₄ := (𝔖.D'.reblock e₁ he₁).spacingAt_eq_vectorBlockSpacing u₀
      rw [hu] at h₄
      exact h₄
    rw [h₃ v v₀ hv₀, h₃ w w₀ hw₀] at h₁
    rw [h₂]
    have h₅ := SequenceAverages.a0_pos (𝔖.D'.reblock e₁ he₁).toSeqDom
    refine le_of_mul_le_mul_left (h₁.trans_eq ?_) h₅
    ring
  have key := h.holder_gaugeFunction_le hU' hβ hβ₁ (ε := δ / 8) (Λ := S.L) (κ := δ / 4) (by positivity)
    (by positivity) (by linarith only [hδr]) hgrow y (f := f) hfLie
  have hκ : δ / 4 + 4 * (δ / 8) = 3 * δ / 4 := by ring
  rw [hV, hκ] at key
  rw [hgf]
  refine key.trans (mul_le_mul_of_nonneg_left hsrc ?_)
  have hB₀ := C.coefficient_nonneg
  unfold retainedGlobalBoundConstant retainedHolderNeighbourConstant Summation.ContSeq.c1
  positivity

/-- **The fourth term**, seen from `x`: it has the factor `(b/a)³`, one power from the Hölder norm of `K` and two from
the gauge function, or two from the values of the current and one from the field norm of `g`. -/
theorem remainder_firstForm_le [NeZero R] (hg : 𝔖.IsAffineFormAt G (U.extend 1).toConfig c x T g)
    (hS₁ : S₁ = (𝔖.D'.reblock e₁ he₁).toSeqDom) (hn : S.size = SequenceAverages.N0 S₁)
    (hβd : β = (1 + βd) / 2) (h : HasBaseOperators hG C S₁ ΩD U' X' J' α₁ β γ)
    (hU' : LatticeKappa.IsGField G U') (hβ : 0 < β) (hβ₁ : β < 1) (hwide : WideDom S₁ (S₁.ef ⁻¹' ΩD))
    (hΩ : ∀ z : Site S.size, z.cast hn ∈ S₁.ef ⁻¹' ΩD ↔ z ∈ 𝔖.Y)
    (hV : AverageHolo.moveC U' (truncD S₁ (S₁.ef ⁻¹' ΩD) X') = V')
    (hV' : V' = (𝔖.cutConfig (U.extend 1).toConfig A).cast hn) (hg' : g' = g.cast hn)
    (hJ' : J' = (𝔖.cutCurrent hG W).cast hn) (hGc : G.carrier ≤ G.complexified)
    (hy : y.1 = SmallFieldBlocks.bc S₁.toDomSeq (x.cast hn)) (hRM : S.L ≤ R * S.L ^ e)
    (hRM' : 2 * S.L ≤ R' * S.L ^ e') (hcol : 𝔖.D'.HasCollar 𝔖.Y) (hδ : 0 ≤ δ)
    (hδr : 3 * δ / 4 ≤ C.P.rate / 8) (hδθ : 5 * δ / 4 ≤ C.θ / 2)
    (hlog : 8 * Real.log S.L ≤ δ * (R * (S.L : ℝ) ^ e)) (hlog' : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e'))
    (h6 : 6 ≤ S.L ^ 𝔖.D.toDomSeq.sc x) (hT : 0 ≤ T) (ht : 0 ≤ t)
    (htN : √N * ((S.L : ℝ) ^ 2 * t) ≤ 1 / 512) (hτ : 0 ≤ τ) (hτL : (S.L : ℝ) ^ 2 * τ ≤ 1 / 32)
    (hτN : (S.L : ℝ) ^ 2 * τ ≤ 1 / (48 * √N)) (hU : IsReferenceField 𝔖 hG t U)
    (hW : IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig A W) :
    retainedDivergenceOperatorResponseNorm V' (WalkFamilies.pfWeight S₁ (5 * δ / 4) y) β
        (responseRemainder hG ΩD V' J' (dirichletDeltaPi S₁ hG
          (⟨fun _ ↦ True, logM, V', J', 1, S₁.ef ⁻¹' ΩD⟩ : PairConcrete.Data S₁ N)
          (piF1 hG (S₁.ef ⁻¹' ΩD) g'))) ≤
      2 * C.Bd * (1 + C.Bd * retainedAverageWeightLoss S₁ C.P.rate) *
        (4 * (Real.exp (δ / 2 * (4 * S.L)) * (8 * (S.L : ℝ) ^ 5 * τ)) *
            (4 * retainedHolderNeighbourConstant S₁ C.P.rate *
                retainedGlobalBoundConstant S₁ C.P.rate (C.P.coefficient N) *
              (1 + 4 * retainedHolderNeighbourConstant S₁ C.P.rate *
                retainedGlobalBoundConstant S₁ C.P.rate (C.P.coefficient N)) * (S.L : ℝ) ^ 4 *
              (Real.exp (δ / 4 * (8 * S.L)) * (560 * (S.L : ℝ) ^ 2))) +
          (firstFormConstant S₁ C.P.rate (C.P.coefficient N) (C.P.B_G_holder β) + 1) *
            (vertexConstant S₁ C.P.rate (C.P.coefficient N) * Real.exp (6 * (δ / 2)) *
              (Real.exp (δ / 2 * (8 * S.L)) *
                ((51 * (S.L : ℝ) ^ 3 + 512 * N * (S.L : ℝ) ^ 2) * (S.L : ℝ) ^ 4 * (t + τ))) *
              (Real.exp (δ / 4 * (8 * S.L)) * (100 * (S.L : ℝ) ^ 2)))) *
        ((𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ 3 * T) := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hL₀ := S.L_pos
  have ha := 𝔖.D.spacingAt_pos x
  have hb := 𝔖.D'.spacingAt_pos x
  have hRM₁ : S.L ≤ R' * S.L ^ e' := by omega
  have hUc : ∀ μ z, (U.extend 1).toConfig μ z ∈ G.complexified := fun μ z ↦ hGc (U.extend 1 μ z).2
  have hVmem : ∀ μ z, V' μ z ∈ G.complexified := fun μ z ↦ by
    obtain ⟨z, rfl⟩ : ∃ z₀ : Site S.size, z₀.cast hn = z := ⟨Site.cast hn.symm z, Site.cast_cast_symm _ _⟩
    rw [hV', Config.cast_apply_cast]; exact hW.cutConfig_mem hUc μ z
  have hglie : ∀ μ z, g' μ z ∈ G.lieC := fun μ z ↦ by
    obtain ⟨z, rfl⟩ : ∃ z₀ : Site S.size, z₀.cast hn = z := ⟨Site.cast hn.symm z, Site.cast_cast_symm _ _⟩
    rw [hg', Form1.cast_apply_cast]; exact hg.mem_lieC μ z
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x := ⟨_, rfl⟩
  have hq₀ : 0 ≤ q := by rw [hq]; positivity
  obtain ⟨K, hK⟩ : ∃ K : Form2 N (SequenceAverages.N0 S₁),
    K = Form2.cast hn (𝔖.curlForm (U.extend 1).toConfig A) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : Form1 N (SequenceAverages.N0 S₁),
    p = (𝔖.currentRest hG (U.extend 1).toConfig A W).cast hn := ⟨_, rfl⟩
  have hKv : ∀ μ ν (z : Site S.size), K μ ν (z.cast hn) = 𝔖.curlForm (U.extend 1).toConfig A μ ν z :=
    fun μ ν z ↦ by rw [hK, Form2.cast_apply_cast]
  have hpv : ∀ μ (z : Site S.size), p μ (z.cast hn) = 𝔖.currentRest hG (U.extend 1).toConfig A W μ z :=
    fun μ z ↦ by rw [hp, Form1.cast_apply_cast]
  have hback : ∀ z : Site (SequenceAverages.N0 S₁), ∃ z₀ : Site S.size, z₀.cast hn = z := fun z ↦
    ⟨Site.cast hn.symm z, Site.cast_cast_symm _ _⟩
  -- the three norms of the current
  have hKH : landauLocalHolderNorm V' (WalkFamilies.pfWeight S₁ (δ / 2) y) β (-2)
      (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2) ≤
        Real.exp (δ / 2 * (4 * S.L)) * (8 * (S.L : ℝ) ^ 5 * τ * q) := by
    have h₁ := hW.isHolderSeen_curlForm (he₁ := he₁) hRM hRM' hcol hδ hlog hlog' (by rw [← hβd]; exact hβ.le)
      (by rw [← hβd]; exact hβ₁.le) hτ
      ((mul_le_mul_of_nonneg_right (le_self_pow₀ hL two_ne_zero) hτ).trans hτL) (U.extend 1).isGField_toConfig x
    subst hS₁
    have h₂ : (((𝔖.D'.reblock e₁ he₁).toSeqDom.L : ℕ) : ℝ) ≤
        (((𝔖.D'.reblock e₁ he₁).toSeqDom.R * (𝔖.D'.reblock e₁ he₁).toSeqDom.L ^
          (𝔖.D'.reblock e₁ he₁).toSeqDom.mM : ℕ) : ℝ) := by
      have h₃ : (𝔖.D'.reblock e₁ he₁).toSeqDom.R * (𝔖.D'.reblock e₁ he₁).toSeqDom.L ^
          (𝔖.D'.reblock e₁ he₁).toSeqDom.mM = R' * S.L ^ e' := DomainSeq.reblock_mul_pow S he₁ R'
      rw [h₃]; exact_mod_cast hRM₁
    have hyx : y = ⟨SmallFieldBlocks.bc (𝔖.D'.reblock e₁ he₁).toSeqDom.toDomSeq (x.cast hn),
      SFBounds.bc_mem_detB (𝔖.D'.reblock e₁ he₁).toSeqDom (x.cast hn)⟩ := Subtype.ext hy
    rw [hyx, hV', hK, hq, hβd]
    exact h₁.landauLocalHolderNorm_le h₂ (by positivity) le_rfl (by positivity)
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Real.exp (δ / 2 * (8 * S.L)) *
    ((51 * (S.L : ℝ) ^ 3 + 512 * N * (S.L : ℝ) ^ 2) * (S.L : ℝ) ^ 4 * (t + τ) * q ^ 2) := ⟨_, rfl⟩
  have hm₀ : 0 ≤ m := by rw [hm]; positivity
  have hKv' : landauValueNorm (WalkFamilies.pfWeight S₁ (δ / 2) y) (-2)
      (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2) ≤ m := by
    have h₁ := landauValueNorm_le_of_seen 𝔖 hS₁ hn hRM₁ hy (r := δ / 2) (κ := δ / 2)
      (m := 2 * (S.L : ℝ) ^ 4 * τ * q ^ 2) (by positivity) le_rfl (by positivity) 2
      (f := fun i : Fin 4 × Fin 4 ↦ K i.1 i.2) fun i z ↦ by
        rw [hKv, hq]
        exact hW.sq_mul_norm_curlForm_seen_le hδ hlog hlog' hτ i.1 i.2 x z
    rw [Nat.cast_ofNat] at h₁
    refine h₁.trans ?_
    rw [hm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h₂ : 2 ≤ 51 * (S.L : ℝ) ^ 3 + 512 * N * (S.L : ℝ) ^ 2 := by
      have h₃ : (1 : ℝ) ≤ (S.L : ℝ) ^ 3 := one_le_pow₀ hL
      have h₄ : (0 : ℝ) ≤ 512 * N * (S.L : ℝ) ^ 2 := by positivity
      linarith only [h₃, h₄]
    have h₃ : τ ≤ t + τ := le_add_of_nonneg_left ht
    gcongr
  have hpv' : landauValueNorm (WalkFamilies.pfWeight S₁ (δ / 2) y) (-3) p ≤ m := by
    have h₁ := landauValueNorm_le_of_seen 𝔖 hS₁ hn hRM₁ hy (r := δ / 2) (κ := δ / 2)
      (m := (49 * (S.L : ℝ) ^ 3 + 512 * N * (S.L : ℝ) ^ 2) * (S.L : ℝ) ^ 4 * (t + τ) * q ^ 2) (by positivity)
      le_rfl (by positivity) 3 (f := p) fun μ z ↦ by
        rw [hpv, hq]
        exact hW.pow_three_mul_norm_currentRest_seen_le hGc hRM hcol hδ hlog hlog' ht htN hτ hτN hU μ x z
    rw [Nat.cast_ofNat] at h₁
    refine h₁.trans ?_
    rw [hm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    gcongr
    norm_num
  have hJdiv : ∀ μ z, (μ, z) ∈ RetainedVariational.supportInteriorBonds S₁ →
      J' μ z = landauDivergenceCurrent V' K 0 p μ z := by
    subst hS₁
    intro μ z hz
    rw [hJ', hV', hK, hp]
    exact LocalisedSetting.cutCurrent_eq_landauDivergenceCurrent he₁ 𝔖 hG (U.extend 1).toConfig A W μ z hz
  -- the two norms of the affine form
  obtain ⟨l, hl⟩ : ∃ l : Form0 N (SequenceAverages.N0 S₁), l = dirichletGaugeFunction S₁ hG
    (⟨fun _ ↦ True, logM, V', J', 1, S₁.ef ⁻¹' ΩD⟩ : PairConcrete.Data S₁ N) (piF1 hG (S₁.ef ⁻¹' ΩD) g') :=
    ⟨_, rfl⟩
  have hgauge := hg.holder_gaugeFunction_le hS₁ hn h hU' hβ hβ₁ hwide hV hV' hg' hVmem hy hRM hRM₁ hδ hδr hlog'
    h6 hT hτ hτL hW
  rw [← hl, ← hq] at hgauge
  have hfield := hg.landauFieldNorm_piF1_le (hG := hG) hS₁ hn hΩ hV' hg' hy hRM hRM₁ hcol hδ hlog' h6 hT hτ hτL hW
  rw [← hq] at hfield
  have hPlie : ∀ μ z, piF1 hG (S₁.ef ⁻¹' ΩD) g' μ z ∈ G.lieC := QLieC.piF1_mem hG (S₁.ef ⁻¹' ΩD) g'
  have hr₁ : landauWeightOfRate (δ / 2) (WalkFamilies.pfWeight S₁ (δ / 2) y) :=
    WalkFamilies.pfWeight_rate (by positivity) y
  have hr₂ : landauWeightOfRate (3 * δ / 4) (WalkFamilies.pfWeight S₁ (3 * δ / 4) y) :=
    WalkFamilies.pfWeight_rate (by positivity) y
  have key := h.remainder_firstForm_le hU' hβ hβ₁ (κ₁ := δ / 2) (κ₂ := 3 * δ / 4) (by positivity) (by positivity)
    (by linarith only [hδθ]) hr₁ hr₂ hV.symm (K := K) (p := p) (A := piF1 hG (S₁.ef ⁻¹' ΩD) g')
    (fun μ ν z ↦ by obtain ⟨z, rfl⟩ := hback z; rw [hKv, hKv]; exact 𝔖.curlForm_antisymm _ A μ ν z)
    (fun μ ν z ↦ by obtain ⟨z, rfl⟩ := hback z; rw [hKv]; exact hW.curlForm_mem hUc μ ν z)
    (fun μ z ↦ by obtain ⟨z, rfl⟩ := hback z; rw [hpv]; exact hW.currentRest_mem hGc μ z)
    hPlie hJdiv hl hm₀ hKv' hpv'
  have hwt : (fun v ↦ WalkFamilies.pfWeight S₁ (δ / 2) y v * WalkFamilies.pfWeight S₁ (3 * δ / 4) y v) =
      WalkFamilies.pfWeight S₁ (5 * δ / 4) y := by
    funext v
    unfold WalkFamilies.pfWeight
    rw [← Real.exp_add]; congr 1; ring
  rw [hwt] at key
  have hB₀ := C.coefficient_nonneg
  have hrate := C.rate_pos
  obtain ⟨hBβ, -, -⟩ := h.sources hU' hβ hβ₁ (WalkFamilies.weight_rate_mono
    (by linarith only [hδr] : 3 * δ / 4 ≤ C.P.rate / 8) hr₂)
  have hFF : 0 ≤ firstFormConstant S₁ C.P.rate (C.P.coefficient N) (C.P.B_G_holder β) := by
    unfold firstFormConstant retainedGlobalSourceHolderConstant retainedGlobalBoundConstant
      retainedHolderNeighbourConstant Summation.ContSeq.c1
    positivity
  have hVC := vertexConstant_nonneg S₁ (r := C.P.rate) hB₀
  have hl₀ : 0 ≤ landauLocalHolderNorm V' (WalkFamilies.pfWeight S₁ (3 * δ / 4) y) β 0 (fun _ : Unit ↦ l) :=
    landauLocalHolderNorm_nonneg V' (fun v ↦ (hr₂.1 v).le) β 0 (fun _ : Unit ↦ l)
  rw [mul_assoc (2 * C.Bd * (1 + C.Bd * retainedAverageWeightLoss S₁ C.P.rate)), ← hq]
  refine key.trans (mul_le_mul_of_nonneg_left ?_ h.remainder_constant_nonneg)
  have h₁ := mul_le_mul hKH hgauge hl₀ (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hfield
    (by positivity : 0 ≤ vertexConstant S₁ C.P.rate (C.P.coefficient N) * Real.exp (6 * (δ / 2)) * m)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (add_nonneg hFF zero_le_one)
  refine (add_le_add ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left h₁ (by norm_num))) h₃).trans_eq ?_
  rw [hm]
  ring

end LocalisedSetting.IsAffineFormAt

end CoreLean.WilsonLoop
