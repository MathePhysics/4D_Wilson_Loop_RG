module

public import CoreLean.WilsonLoop.Core.AffineTermsSeen
public import CoreLean.WilsonLoop.Core.ChangeOfBackground
public import CoreLean.WilsonLoop.Core.ResponseNearSite
public import CoreLean.WilsonLoop.Lattice.PathIncrement

/-!
# From the norms of the operators to the norms of the reference field

The operators of Core, `lem:collar-kernels` belong to a base `W = e^{ia₀𝐒}U`, and their norms contain the differences
with respect to `W`. The norm `N(c; x)` and the Hölder condition of `lem:collar-response` contain those with respect
to the reference field `U`. This file bounds the second by the first at a site `x` of `Y`. If the spacing of `x` is
larger than `a₀`, the sites within the spacing lie in `Y`, where the two backgrounds are close. If the spacing is
`a₀`, the values of the form at the sites near `x` are sufficient.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.mem_Y_of_d1_le`: the sites within the spacing lie in `Y`.
* `CoreLean.WilsonLoop.IsBaseRep.reference_bounds_of_responseNorm_le`: the exchange, for a spacing larger than `a₀`.
* `CoreLean.WilsonLoop.reference_bounds_of_values`: the case of the spacing `a₀`.

## References

* Core, `lem:collar-response`; `eq:unit-norms`, `eq:base`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports WalkLocal SFBounds SequenceOperators Lattices SequenceIndex SequenceAverages PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {R R' : ℕ} [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {hG : G.LieInput} {e₁ : ℕ} {he₁ : e₁ ≤ e'}

omit [NeZero N] in
/-- **The sites within the spacing of a site of `Ω'_1` lie in `Y`.** -/
theorem LocalisedSetting.mem_Y_of_d1_le (hcol : 𝔖.D'.HasCollar 𝔖.Y) (hRM' : 10 * S.L ≤ R' * S.L ^ e')
    {x z : Site S.size} (hsc : 1 ≤ 𝔖.D'.toDomSeq.sc x) (hz : d1 x z ≤ S.L ^ 𝔖.D'.toDomSeq.sc x + 2) : z ∈ 𝔖.Y := by
  have hL := S.three_le_L
  have hΩ : ∀ v : Site S.size, 1 ≤ 𝔖.D'.toDomSeq.sc v → v ∈ 𝔖.D'.Ω 1 := fun v hv ↦
    𝔖.D'.mem_toDomSeq_Ω.1 ((𝔖.D'.toDomSeq.mem_iff v 1).2 hv)
  have hd : dinf z x ≤ S.L ^ 𝔖.D'.toDomSeq.sc x + 2 := by
    rw [dinf_comm]; exact (dinf_le_d1 x z).trans hz
  rcases Nat.lt_or_ge (𝔖.D'.toDomSeq.sc x) 2 with h | h
  · have h₁ : 𝔖.D'.toDomSeq.sc x = 1 := by omega
    rw [h₁, pow_one] at hd
    exact hcol z x (hΩ x hsc) (by omega)
  · have h₁ : 𝔖.D'.toDomSeq.sc x ≤ 𝔖.D'.toDomSeq.sc z + 1 := by
      refine 𝔖.D'.toDomSeq.sc_le_succ_of_dinf_le_mul_pow_pred ?_
      have h₂ : S.L ^ 𝔖.D'.toDomSeq.sc x = S.L * S.L ^ (𝔖.D'.toDomSeq.sc x - 1) := by
        rw [← pow_succ']; congr 1; omega
      have h₃ : 1 ≤ S.L ^ (𝔖.D'.toDomSeq.sc x - 1) := Nat.one_le_pow _ _ S.L_pos
      have h₄ : dinf z x ≤ (R' * S.L ^ e') * S.L ^ (𝔖.D'.toDomSeq.sc x - 1) := by
        calc dinf z x ≤ S.L * S.L ^ (𝔖.D'.toDomSeq.sc x - 1) + 2 := by rw [← h₂]; exact hd
          _ ≤ (10 * S.L) * S.L ^ (𝔖.D'.toDomSeq.sc x - 1) := by nlinarith only [h₃, hL]
          _ ≤ _ := Nat.mul_le_mul_right _ hRM'
      have h₅ : 𝔖.D'.toDomSeq.RM = ((R' * S.L ^ e' : ℕ) : ℝ) := by rw [𝔖.D'.toDomSeq_RM]
      rw [h₅]; exact_mod_cast h₄
    exact hcol z z (hΩ z (by omega)) (by rw [dinf_self]; exact Nat.zero_le _)

section Cast

variable {n n' : ℕ} (h : n = n') (a : ℂ) (V : Config N n) (g : Form1 N n) (κ ν : Fin 4) (z : Site n)

omit [NeZero N] in
private theorem Dfw_cast_apply' : Dfw a (V.cast h) ν ((g.cast h) κ) (z.cast h) = Dfw a V ν (g κ) z := by
  subst h; rfl

omit [NeZero N] in
/-- The holonomies, the shortest paths, and the distances on the two lattices of equal size. -/
private theorem exists_path_cast {x x' : Site n} {γ : List (Bond n)} (hγ : IsShortest x x' γ) :
    ∃ γ' : List (Bond n'), IsShortest (x.cast h) (x'.cast h) γ' ∧ (V.cast h).hol γ' = V.hol γ := by
  subst h; exact ⟨γ, hγ, rfl⟩

end Cast

/-- **The exchange of the base for the reference field** at a site with a spacing `b > a₀`: a form `E` whose norm at
the base, in the weight which decays from `x`, is at most `M` satisfies `N(E; x) ≤ 3K₀M` in the unit `b`, and its
first differences satisfy the Hölder condition with `11K₀M`, where `K₀ = L²e^{11κL}`. -/
theorem IsBaseRep.reference_bounds_of_responseNorm_le {S₁ : SeqDom} {V' : Config N (SequenceAverages.N0 S₁)}
    {y : Bp S₁} {βd τ κ β M : ℝ} {U : Config N S.size} {W : Config N S.size} {A E : Form1 N S.size}
    {x : Site S.size} (hW : IsBaseRep 𝔖 hG βd τ U A W) (hU : LatticeKappa.IsGField G U)
    (hS₁ : S₁ = (𝔖.D'.reblock e₁ he₁).toSeqDom) (hn : S.size = SequenceAverages.N0 S₁)
    (hV' : V' = (𝔖.cutConfig U A).cast hn) (hy : y.1 = SmallFieldBlocks.bc S₁.toDomSeq (x.cast hn))
    (hAd : ∀ {x x' : Site (SequenceAverages.N0 S₁)} {π : List (Bond (SequenceAverages.N0 S₁))},
      IsShortest x x' π → Blocks.d1 x x' ≤ S₁.L ^ S₁.toDomSeq.sc x → ∀ Z : Matrix (Fin N) (Fin N) ℂ,
        ‖Ad (V'.hol π) Z‖ ≤ 2 * ‖Z‖)
    (hcol : 𝔖.D'.HasCollar 𝔖.Y) (hRM' : 10 * S.L ≤ R' * S.L ^ e') (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hτ : 0 ≤ τ) (hτL : (S.L : ℝ) ^ 2 * τ ≤ 1 / 32) (hx : x ∈ 𝔖.Y) (hsc : 1 ≤ 𝔖.D'.toDomSeq.sc x)
    (hE : retainedDivergenceOperatorResponseNorm V' (WalkFamilies.pfWeight S₁ κ y) β (E.cast hn) ≤ M) :
    unitNorm U E (𝔖.D'.spacingAt x) x ≤ 3 * ((S.L : ℝ) ^ 2 * Real.exp (κ * (11 * S.L)) * M) ∧
    ∀ x' γ, IsShortest x x' γ → d1 x x' ≤ S.L ^ 𝔖.D'.toDomSeq.sc x →
      𝔖.D'.spacingAt x ^ 2 * gradIncrement U E x x' γ ≤
        11 * ((S.L : ℝ) ^ 2 * Real.exp (κ * (11 * S.L)) * M) *
          ((d1 x x' : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ β := by
  have hspac : ∀ v : Site S.size, vectorBlockSpacing S₁ (v.cast hn) = 𝔖.D'.spacingAt v := by
    subst hS₁
    exact fun v ↦ ((𝔖.D'.reblock e₁ he₁).spacingAt_eq_vectorBlockSpacing v).symm
  have hscS : ∀ v : Site S.size, S₁.toDomSeq.sc (v.cast hn) = 𝔖.D'.toDomSeq.sc v := by
    subst hS₁
    exact fun v ↦ (𝔖.D'.reblock e₁ he₁).sc_toSeqDom_cast v
  have hd1 : ∀ v w : Site S.size, Blocks.d1 (v.cast hn) (w.cast hn) = d1 v w := fun v w ↦ CoreLean.Blocks.d1_cast hn v w
  have hL₁ : S₁.L = S.L := by rw [hS₁]; rfl
  have hRM₁ : 10 * (S₁.L : ℝ) ≤ ((S₁.R * S₁.L ^ S₁.mM : ℕ) : ℝ) := by
    have h₁ : S₁.R * S₁.L ^ S₁.mM = R' * S.L ^ e' := by
      rw [hS₁]; exact DomainSeq.reblock_mul_pow S he₁ R'
    rw [h₁, hL₁]; exact_mod_cast hRM'
  have haC : PairConcrete.aC S₁ = (S.spacing 0 : ℂ) := LocalisedSetting.aC_eq (𝔖 := 𝔖) hS₁
  have hyx : y = ⟨SmallFieldBlocks.bc S₁.toDomSeq (x.cast hn), SFBounds.bc_mem_detB S₁ (x.cast hn)⟩ :=
    Subtype.ext hy
  rw [hyx] at hE
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have ha₀ := S.spacing_pos 0
  obtain ⟨b, hb'⟩ : ∃ b : ℝ, b = 𝔖.D'.spacingAt x := ⟨_, rfl⟩
  have hb : 0 < b := by rw [hb']; exact 𝔖.D'.spacingAt_pos x
  have hb₀ : S.spacing 0 ≤ b := by rw [hb']; exact S.spacing_monotone (Nat.zero_le _)
  have hbeq : b = (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc x * S.spacing 0 := by rw [hb']; exact S.spacing_eq_pow_mul _
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = (S.L : ℝ) ^ 2 * Real.exp (κ * (11 * S.L)) * M := ⟨_, rfl⟩
  rw [← hb', ← hK₀]
  -- the values and the first differences at the base
  have hnear : ∀ p : Site S.size, d1 x p ≤ S.L ^ 𝔖.D'.toDomSeq.sc x →
      (∀ μ, b * ‖E μ p‖ ≤ K₀) ∧ ∀ ν μ, b ^ 2 * ‖Dfw (S.spacing 0 : ℂ) (𝔖.cutConfig U A) ν (E μ) p‖ ≤ K₀ := by
    intro p hp
    have h₁ := bounds_near_of_responseNorm_le (S := S₁) hRM₁ hκ V' (E.cast hn) (x := x.cast hn) (z := p.cast hn)
      (by rw [hd1, hscS, hL₁]; omega) hE
    rw [hspac, hL₁, ← hK₀, ← hb'] at h₁
    refine ⟨fun μ ↦ ?_, fun ν μ ↦ ?_⟩
    · have h₂ := h₁.1 μ
      rwa [Form1.cast_apply_cast] at h₂
    · have h₂ := h₁.2 ν μ
      rwa [haC, hV', Dfw_cast_apply'] at h₂
  have hK₀₀ : 0 ≤ K₀ := by
    have h₁ := (hnear x (by rw [Transports.d1_self]; exact Nat.zero_le _)).1 0
    exact (by positivity : (0 : ℝ) ≤ b * ‖E 0 x‖).trans h₁
  have hYn : ∀ p, d1 x p ≤ S.L ^ 𝔖.D'.toDomSeq.sc x + 1 → p ∈ 𝔖.Y := fun p hp ↦
    LocalisedSetting.mem_Y_of_d1_le hcol hRM' hsc (hp.trans (Nat.le_succ _))
  have hYν : ∀ p, d1 x p ≤ S.L ^ 𝔖.D'.toDomSeq.sc x → ∀ ν, p + unit S.size ν ∈ 𝔖.Y := fun p hp ν ↦
    hYn _ ((Transports.d1_triangle x p _).trans (Nat.add_le_add hp (by
      have h₁ := d1_pend_le (s := p) (γ := [(⟨p, ν, true⟩ : Bond S.size)]) ⟨rfl, trivial⟩
      exact h₁)))
  -- the base is the move of the reference field
  have hVU : ∀ p, d1 x p ≤ S.L ^ 𝔖.D'.toDomSeq.sc x → ∀ ν,
      𝔖.cutConfig U A ν p = expMul (S.spacing 0 : ℂ) A U ν p := fun p hp ν ↦
    LocalisedSetting.IsAffineFormAt.cutConfig_eq (hYn p (hp.trans (Nat.le_succ _))) (hYν p hp ν)
  have hgrad : ∀ p, d1 x p ≤ S.L ^ 𝔖.D'.toDomSeq.sc x → ∀ i,
      gradU (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) E i p =
        gradU (S.spacing 0 : ℂ) (𝔖.cutConfig U A) E i p := fun p hp i ↦ by
    change (S.spacing 0 : ℂ)⁻¹ • (Ad (expMul (S.spacing 0 : ℂ) A U i.1 p) _ - _) =
      (S.spacing 0 : ℂ)⁻¹ • (Ad (𝔖.cutConfig U A i.1 p) _ - _)
    rw [hVU p hp i.1]
  -- the form of the base in the spacing
  obtain ⟨τ', hτ'⟩ : ∃ τ' : ℝ, τ' = (S.L : ℝ) ^ 2 * τ := ⟨_, rfl⟩
  have hτ'₀ : 0 ≤ τ' := by rw [hτ']; positivity
  rw [← hτ'] at hτL
  have hAn : ∀ p, d1 x p ≤ S.L ^ 𝔖.D'.toDomSeq.sc x → unitNorm U A b p ≤ τ' := fun p hp ↦ by
    have hpY := hYn p (hp.trans (Nat.le_succ _))
    have h₁ := hW.unitNorm_le p hpY
    have h₂ : b ≤ S.L * 𝔖.D.spacingAt p := by
      have h₃ : 𝔖.D'.toDomSeq.sc x ≤ 𝔖.D'.toDomSeq.sc p + 1 := by
        refine 𝔖.D'.toDomSeq.sc_le_succ_of_dinf_le_pow ?_ (by rw [dinf_comm]; exact (dinf_le_d1 x p).trans hp)
        rw [𝔖.D'.toDomSeq_RM]
        have h₄ : S.L ≤ R' * S.L ^ e' := by omega
        exact_mod_cast h₄
      have h₄ : b ≤ S.L * 𝔖.D'.spacingAt p := by
        have h₅ : 𝔖.D'.spacingAt p = (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc p * S.spacing 0 := S.spacing_eq_pow_mul _
        rw [hbeq, h₅, ← mul_assoc, ← pow_succ']
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL h₃) ha₀.le
      exact h₄.trans (mul_le_mul_of_nonneg_left (𝔖.spacingAt_le p) (by positivity))
    have hap := 𝔖.D.spacingAt_pos p
    unfold unitNorm at h₁ ⊢
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ‖fun μ ↦ A μ p‖ := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v : ℝ, v = ‖fun i ↦ gradU (S.spacing 0 : ℂ) U A i p‖ := ⟨_, rfl⟩
    have hu₀ : 0 ≤ u := by rw [hu]; exact norm_nonneg _
    have hv₀ : 0 ≤ v := by rw [hv]; exact norm_nonneg _
    rw [← hu, ← hv] at h₁ ⊢
    calc b * u + b ^ 2 * v ≤ (S.L * 𝔖.D.spacingAt p) * u + (S.L * 𝔖.D.spacingAt p) ^ 2 * v := by gcongr
      _ ≤ ((S.L : ℝ) ^ 2 * 𝔖.D.spacingAt p) * u + (S.L * 𝔖.D.spacingAt p) ^ 2 * v := by
          gcongr; exact le_self_pow₀ hL two_ne_zero
      _ = (S.L : ℝ) ^ 2 * (𝔖.D.spacingAt p * u + 𝔖.D.spacingAt p ^ 2 * v) := by ring
      _ ≤ (S.L : ℝ) ^ 2 * τ := by gcongr
      _ = τ' := hτ'.symm
  have hAv : ∀ p, d1 x p ≤ S.L ^ 𝔖.D'.toDomSeq.sc x → ∀ μ, b * ‖A μ p‖ ≤ τ' := fun p hp μ ↦ by
    refine le_trans ?_ (hAn p hp)
    unfold unitNorm
    have h₁ := mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ ↦ A μ p) μ) hb.le
    have h₂ : 0 ≤ b ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) U A i p‖ := by positivity
    linarith only [h₁, h₂]
  -- the norm with respect to the reference field
  have hEn : ∀ p, d1 x p ≤ S.L ^ 𝔖.D'.toDomSeq.sc x → unitNorm U E b p ≤ 3 * K₀ := fun p hp ↦ by
    have h₁ := unitNorm_le_expMul (c := E) hU hb₀ hτL (hAv p hp)
    have h₂ : unitNorm (expMul (S.spacing 0 : ℂ) A U) E b p ≤ 2 * K₀ := by
      unfold unitNorm
      have h₃ : ‖fun μ ↦ E μ p‖ ≤ K₀ / b := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦ by
        rw [le_div_iff₀' hb]; exact (hnear p hp).1 μ
      have h₄ : ‖fun i ↦ gradU (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) E i p‖ ≤ K₀ / b ^ 2 :=
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ by
          rw [hgrad p hp i, le_div_iff₀' (by positivity)]; exact (hnear p hp).2 i.1 i.2
      rw [le_div_iff₀' hb] at h₃
      rw [le_div_iff₀' (by positivity)] at h₄
      linarith only [h₃, h₄]
    have h₃ : (1 + 16 * τ') * unitNorm (expMul (S.spacing 0 : ℂ) A U) E b p ≤ 3 / 2 * (2 * K₀) :=
      mul_le_mul (by linarith only [hτL]) h₂ (unitNorm_nonneg hb.le) (by norm_num)
    linarith only [h₁, h₃]
  refine ⟨hEn x (by rw [Transports.d1_self]; exact Nat.zero_le _), fun x' γ hγ hd ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (d1 x x') with h0 | h0
  · rw [gradIncrement_of_d1_eq_zero hγ h0, mul_zero]; positivity
  have hne : x.cast hn ≠ x'.cast hn := fun h₁ ↦ by
    have h₂ := hd1 x x'
    rw [h₁, Transports.d1_self] at h₂
    omega
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (d1 x x' : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x := ⟨_, rfl⟩
  have hpow : (0 : ℝ) < (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc x := by positivity
  have hs₀ : 0 < s := by rw [hs]; positivity
  have hs₁ : s ≤ 1 := by rw [hs, div_le_one hpow]; exact_mod_cast hd
  have hsβ : s ≤ s ^ β := by
    calc s = s ^ (1 : ℝ) := (Real.rpow_one s).symm
      _ ≤ s ^ β := Real.rpow_le_rpow_of_exponent_ge hs₀ hs₁ hβ₁
  have hsb : S.spacing 0 * d1 x x' / b = s := by rw [hs, hbeq]; field_simp
  rw [← hs]
  -- the increment at the base
  have hbase : b ^ 2 * gradIncrement (expMul (S.spacing 0 : ℂ) A U) E x x' γ ≤ 6 * K₀ * s ^ β := by
    obtain ⟨γ', hγ', hhol⟩ := exists_path_cast hn (𝔖.cutConfig U A) hγ
    have hholU : (expMul (S.spacing 0 : ℂ) A U).hol γ = (𝔖.cutConfig U A).hol γ := by
      have hval : ∀ c ∈ γ, (expMul (S.spacing 0 : ℂ) A U).val c = (𝔖.cutConfig U A).val c := fun c hc ↦ ?_
      · unfold Config.hol
        rw [List.map_congr_left hval]
      obtain ⟨h₁, h₂⟩ := between_of_shortest hγ c hc
      obtain ⟨p, ν, σ⟩ := c
      cases σ
      · have h₃ : d1 x (p - unit S.size ν) ≤ S.L ^ 𝔖.D'.toDomSeq.sc x :=
          (Nat.le_add_right _ _).trans (h₂.le.trans hd)
        change (expMul (S.spacing 0 : ℂ) A U ν (p - unit S.size ν))⁻¹ = (𝔖.cutConfig U A ν (p - unit S.size ν))⁻¹
        rw [hVU _ h₃ ν]
      · have h₃ : d1 x p ≤ S.L ^ 𝔖.D'.toDomSeq.sc x := (Nat.le_add_right _ _).trans (h₁.le.trans hd)
        exact (hVU p h₃ ν).symm
    have h₁ := (bounds_of_responseNorm_le (S := S₁) hRM₁ hκ hβ hβ₁ V' (E.cast hn) (x.cast hn) hE).2.2
    have h₂ : gradIncrement (expMul (S.spacing 0 : ℂ) A U) E x x' γ ≤ 6 * K₀ * s ^ β / b ^ 2 := by
      unfold gradIncrement
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
      have h₃ := h₁ i.1 i.2 (x'.cast hn) γ' hne (by rw [hd1, hscS, hL₁]; exact hd) hγ'
        (hAd hγ' (by rw [hd1, hscS, hL₁]; exact hd))
      rw [hspac, hd1, hscS, hL₁, ← hb', ← hs, haC] at h₃
      rw [hV'] at h₃
      rw [Dfw_cast_apply', Dfw_cast_apply', hhol] at h₃
      rw [le_div_iff₀' (by positivity)]
      change b ^ 2 * ‖Ad ((expMul (S.spacing 0 : ℂ) A U).hol γ)
        (gradU (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) E i x') -
          gradU (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) E i x‖ ≤ _
      rw [hgrad x' hd i, hgrad x (by rw [Transports.d1_self]; exact Nat.zero_le _) i, hholU]
      refine h₃.trans ?_
      have hM : 0 ≤ M := by
        have h₄ : 0 < (S.L : ℝ) ^ 2 * Real.exp (κ * (11 * S.L)) := by positivity
        exact nonneg_of_mul_nonneg_right (by rw [hK₀] at hK₀₀; exact hK₀₀) h₄
      have h₄ : Real.exp (κ * (9 * S.L)) ≤ Real.exp (κ * (11 * S.L)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith only [hL]) hκ)
      rw [hK₀]
      calc 6 * (S.L : ℝ) ^ 2 * Real.exp (κ * (9 * S.L)) * s ^ β * M
          ≤ 6 * (S.L : ℝ) ^ 2 * Real.exp (κ * (11 * S.L)) * s ^ β * M := by gcongr
        _ = _ := by ring
    rwa [le_div_iff₀' (by positivity)] at h₂
  have hdiff := sq_mul_abs_gradIncrement_expMul_sub_le (c := E) (m := 3 * K₀) hU hb₀ hτL hγ
    (by
      have h₁ : S.spacing 0 * d1 x x' = s * b := by rw [← hsb]; field_simp
      rw [h₁]; exact mul_le_of_le_one_left hb.le hs₁)
    (fun p hp ↦ hAn p (hp.trans hd)) fun p hp ↦ hEn p (hp.trans hd)
  rw [hsb] at hdiff
  have h₁ : 47 * τ' * (3 * K₀) * s ≤ 5 * K₀ * s ^ β := by
    calc 47 * τ' * (3 * K₀) * s ≤ 47 * (1 / 32) * (3 * K₀) * s ^ β := by gcongr
      _ = 141 / 32 * (K₀ * s ^ β) := by ring
      _ ≤ 5 * (K₀ * s ^ β) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  have h₂ : gradIncrement U E x x' γ ≤ gradIncrement (expMul (S.spacing 0 : ℂ) A U) E x x' γ +
      |gradIncrement (expMul (S.spacing 0 : ℂ) A U) E x x' γ - gradIncrement U E x x' γ| := by
    have h₃ := neg_abs_le (gradIncrement (expMul (S.spacing 0 : ℂ) A U) E x x' γ - gradIncrement U E x x' γ)
    have h₄ := le_abs_self (gradIncrement (expMul (S.spacing 0 : ℂ) A U) E x x' γ - gradIncrement U E x x' γ)
    linarith only [h₃, h₄]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg b)
  linarith only [hbase, hdiff, h₁, h₃]

omit [NeZero N] in
/-- **The spacing `a₀`**: at the finest spacing the values of a form at the sites near `x` bound its norm and the
increments of its first differences to the neighbours. -/
theorem reference_bounds_of_values {U : Config N S.size} (hU : LatticeKappa.IsGField G U) {E : Form1 N S.size}
    {x : Site S.size} {M β : ℝ} (hE : ∀ μ z, d1 x z ≤ 2 → S.spacing 0 * ‖E μ z‖ ≤ M) :
    unitNorm U E (S.spacing 0) x ≤ 3 * M ∧
    ∀ x' γ, IsShortest x x' γ → d1 x x' ≤ 1 →
      S.spacing 0 ^ 2 * gradIncrement U E x x' γ ≤ 4 * M * (d1 x x' : ℝ) ^ β := by
  have ha₀ := S.spacing_pos 0
  have hM : 0 ≤ M := (by positivity : (0 : ℝ) ≤ S.spacing 0 * ‖E 0 x‖).trans
    (hE 0 x (by rw [Transports.d1_self]; exact Nat.zero_le _))
  have hgrad : ∀ p, d1 x p ≤ 1 → ∀ i, S.spacing 0 ^ 2 * ‖gradU (S.spacing 0 : ℂ) U E i p‖ ≤ 2 * M := fun p hp i ↦ by
    have h₁ : ‖gradU (S.spacing 0 : ℂ) U E i p‖ =
        (S.spacing 0)⁻¹ * ‖Ad (U i.1 p) (E i.2 (p + unit S.size i.1)) - E i.2 p‖ := by
      change ‖(S.spacing 0 : ℂ)⁻¹ • _‖ = _
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha₀.le]
    have h₂ : ‖Ad (U i.1 p) (E i.2 (p + unit S.size i.1)) - E i.2 p‖ ≤
        ‖E i.2 (p + unit S.size i.1)‖ + ‖E i.2 p‖ := by
      refine (norm_sub_le _ _).trans_eq ?_
      rw [G.opNorm_Ad (hU i.1 p) (E i.2 (p + unit S.size i.1))]
    have h₃ := hE i.2 p (hp.trans one_le_two)
    have h₄ := hE i.2 (p + unit S.size i.1) ((Transports.d1_triangle x p _).trans (Nat.add_le_add hp (by
      have h₅ := d1_pend_le (s := p) (γ := [(⟨p, i.1, true⟩ : Bond S.size)]) ⟨rfl, trivial⟩
      exact h₅)))
    rw [h₁]
    calc S.spacing 0 ^ 2 * ((S.spacing 0)⁻¹ * ‖Ad (U i.1 p) (E i.2 (p + unit S.size i.1)) - E i.2 p‖)
        = S.spacing 0 * ‖Ad (U i.1 p) (E i.2 (p + unit S.size i.1)) - E i.2 p‖ := by field_simp
      _ ≤ S.spacing 0 * (‖E i.2 (p + unit S.size i.1)‖ + ‖E i.2 p‖) := by gcongr
      _ ≤ 2 * M := by linarith only [h₃, h₄]
  have hgradn : ∀ p, d1 x p ≤ 1 → ∀ i, ‖gradU (S.spacing 0 : ℂ) U E i p‖ ≤ 2 * M / S.spacing 0 ^ 2 := fun p hp i ↦ by
    rw [le_div_iff₀' (by positivity)]; exact hgrad p hp i
  have hxx : d1 x x ≤ 1 := by rw [Transports.d1_self]; exact Nat.zero_le _
  refine ⟨?_, fun x' γ hγ hd ↦ ?_⟩
  · unfold unitNorm
    have h₁ : ‖fun μ ↦ E μ x‖ ≤ M / S.spacing 0 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦ by
      rw [le_div_iff₀' ha₀]; exact hE μ x (hxx.trans one_le_two)
    have h₂ : ‖fun i ↦ gradU (S.spacing 0 : ℂ) U E i x‖ ≤ 2 * M / S.spacing 0 ^ 2 :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ hgradn x hxx i
    rw [le_div_iff₀' ha₀] at h₁
    rw [le_div_iff₀' (by positivity)] at h₂
    linarith only [h₁, h₂]
  · rcases Nat.eq_zero_or_pos (d1 x x') with h0 | h0
    · rw [gradIncrement_of_d1_eq_zero hγ h0, mul_zero]; positivity
    have h1 : d1 x x' = 1 := by omega
    have hV : U.hol γ ∈ G.carrier := hol_mem_of_forall_bond fun c _ ↦ hU _ _
    have h₁ : gradIncrement U E x x' γ ≤ 4 * M / S.spacing 0 ^ 2 := by
      unfold gradIncrement
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
      refine (norm_sub_le _ _).trans ?_
      rw [G.opNorm_Ad hV]
      refine (add_le_add (hgradn x' hd i) (hgradn x hxx i)).trans_eq ?_
      ring
    rw [le_div_iff₀' (by positivity)] at h₁
    rw [h1, Nat.cast_one, Real.one_rpow, mul_one]
    exact h₁

end CoreLean.WilsonLoop
