module

public import CoreLean.WilsonLoop.Core.BaseAffineSources
public import CoreLean.WilsonLoop.Core.BaseCurrentSeen
public import CoreLean.WilsonLoop.Core.GaugeFunctionNorm
public import CoreLean.WilsonLoop.Core.ResponseIdentity

/-!
# The terms of the response to the affine form, seen from the site

The response to the affine form `g` of a field at a site `x` is a sum of five terms (Core, `eq:affine-terms`). This
file bounds the first three, the curl, the divergence and the plaquettes, in the norm of the operators with the
weight about the block of `x`. Their sources are at most `MT/a³` in the unit `a = a(x)`, and the operators measure in
the spacing `b = b(x)`: seen from `x`, they give the factor `(b/a)³`.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.landauValueNorm_innerCut1_le`: the norm of a source, seen from `x`.
* `CoreLean.WilsonLoop.LocalisedSetting.moveC_truncD_eq`: the configuration of the operators.
* `CoreLean.WilsonLoop.LocalisedSetting.IsAffineFormAt.remainder_curl_le`,
  `CoreLean.WilsonLoop.LocalisedSetting.IsAffineFormAt.remainder_divergence_le`,
  `CoreLean.WilsonLoop.LocalisedSetting.IsAffineFormAt.remainder_plaquettes_le`: the three terms.

## References

* Core, `lem:collar-response`, `eq:affine-terms`, `eq:affine-response`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports WalkLocal SFBounds SequenceOperators Lattices SequenceIndex SequenceAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {R R' : ℕ} [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {hG : G.LieInput} {e₁ : ℕ} {he₁ : e₁ ≤ e'}

local notation "logM" => (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ))

omit [NeZero N] in
/-- **The configuration of the operators** of the localised sequence at a base. -/
theorem LocalisedSetting.moveC_truncD_eq (𝔖 : LocalisedSetting he R he' R') (he₁ : e₁ ≤ e')
    (U : Config N S.size) (A : Form1 N S.size) :
    AverageHolo.moveC (U.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
        (truncD (𝔖.D'.reblock e₁ he₁).toSeqDom ((𝔖.D'.reblock e₁ he₁).toSeqDom.ef ⁻¹' S.toTorus 𝔖.Y)
          ((𝔖.cutForm A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)) =
      (𝔖.cutConfig U A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0 := by
  rw [𝔖.truncD_cutForm he₁ A, 𝔖.moveC_cast_cutForm]

/-- **The norm of a source which is bounded in the unit**, seen from the site `x`: if `a(x)³‖F(z)‖ ≤ M` at the sites
whose neighbourhood lies in `Y`, then the norm of the order `-3` of `F`, cut off to the bonds with an end in `Ω'₁`,
has the factor `(b/a)³`. -/
theorem LocalisedSetting.landauValueNorm_innerCut1_le (𝔖 : LocalisedSetting he R he' R') {S₁ : SeqDom}
    (hS₁ : S₁ = (𝔖.D'.reblock e₁ he₁).toSeqDom) (hn : S.size = SequenceAverages.N0 S₁)
    (hRM' : S.L ≤ R' * S.L ^ e') (hcol : 𝔖.D'.HasCollar 𝔖.Y) {δ : ℝ} (hδ : 0 ≤ δ)
    (hlog' : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e')) {x : Site S.size} {y : Bp S₁}
    (hy : y.1 = SmallFieldBlocks.bc S₁.toDomSeq (x.cast hn)) {M : ℝ} (hM : 0 ≤ M)
    {F : Form1 N (SequenceAverages.N0 S₁)}
    (hF : ∀ (κ : Fin 4) (z : Site S.size), (∀ w, dinf w z ≤ 3 → w ∈ 𝔖.Y) →
      𝔖.D.spacingAt x ^ 3 * ‖F κ (z.cast hn)‖ ≤ M) :
    landauValueNorm (WalkFamilies.pfWeight S₁ (δ / 2) y) (-3) (innerCut1 S₁ F) ≤
      Real.exp (δ / 2 * (8 * S.L)) *
        ((S.L : ℝ) ^ 3 * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ 3 * M) := by
  have hmem : ∀ v : Site S.size, v.cast hn ∈ S₁.toDomSeq.Ω 1 → v ∈ 𝔖.D'.Ω 1 := by
    subst hS₁
    intro v hv
    have h₁ := ((𝔖.D'.reblock e₁ he₁).toSeqDom.toDomSeq.mem_iff _ 1).1 hv
    rw [(𝔖.D'.reblock e₁ he₁).sc_toSeqDom_cast v] at h₁
    exact (𝔖.D'.toDomSeq.mem_iff v 1).2 h₁
  have hspac : ∀ v : Site S.size, vectorBlockSpacing S₁ (v.cast hn) = 𝔖.D'.spacingAt v := by
    subst hS₁
    exact fun v ↦ ((𝔖.D'.reblock e₁ he₁).spacingAt_eq_vectorBlockSpacing v).symm
  have hdF : ∀ v w : Site S.size, S₁.dF (v.cast hn) (w.cast hn) = 𝔖.D'.siteDist v w := by
    subst hS₁
    exact fun v w ↦ DomainSeq.dF_reblock_cast he₁ 𝔖.D' v w
  have hL₁ : S₁.L = S.L := by rw [hS₁]; rfl
  have hRM₁ : (S₁.L : ℝ) ≤ ((S₁.R * S₁.L ^ S₁.mM : ℕ) : ℝ) := by
    have h₁ : S₁.R * S₁.L ^ S₁.mM = R' * S.L ^ e' := by
      rw [hS₁]; exact DomainSeq.reblock_mul_pow S he₁ R'
    rw [h₁, hL₁]; exact_mod_cast hRM'
  have ha := 𝔖.D.spacingAt_pos x
  have hb := 𝔖.D'.spacingAt_pos x
  have hyx : y = ⟨SmallFieldBlocks.bc S₁.toDomSeq (x.cast hn), SFBounds.bc_mem_detB S₁ (x.cast hn)⟩ :=
    Subtype.ext hy
  have key := landauValueNorm_pfWeight_le (S := S₁) hRM₁ (r := δ / 2) (κ := δ / 2)
    (m := (S.L : ℝ) ^ 3 * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ 3 * M) (by positivity) le_rfl
    (by positivity) 3 (x.cast hn) (f := innerCut1 S₁ F) fun κ z ↦ by
      obtain ⟨z, rfl⟩ : ∃ z₀ : Site S.size, z₀.cast hn = z := ⟨Site.cast hn.symm z, Site.cast_cast_symm _ _⟩
      by_cases hz : (κ, z.cast hn) ∈ RetainedVariational.supportInteriorBonds S₁
      swap
      · have h₂ : innerCut1 S₁ F κ (z.cast hn) = 0 :=
          Set.indicator_of_notMem (s := {z | (κ, z) ∈ RetainedVariational.supportInteriorBonds S₁}) hz _
        rw [h₂, norm_zero, mul_zero]
        positivity
      have h3 := S.three_le_L
      have hnear : ∀ w, dinf w z ≤ 3 → w ∈ 𝔖.Y := fun w hw ↦ by
        rcases hz with h | h
        · exact hcol w z (hmem z h) (by omega)
        · refine hcol w (z + unit S.size κ) (hmem _ (by rw [Site.cast_add_unit]; exact h)) ?_
          have h₁ := dinf_triangle w z (z + unit S.size κ)
          have h₂ := dinf_add_unit z κ
          rw [dinf_comm] at h₂
          omega
      rw [innerCut1_apply_of_mem F hz, hspac, hdF]
      have h₁ : ‖F κ (z.cast hn)‖ ≤ M / 𝔖.D.spacingAt x ^ 3 := by
        rw [le_div_iff₀' (pow_pos ha 3)]; exact hF κ z hnear
      obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (δ / 8 * 𝔖.D'.siteDist x z) := ⟨_, rfl⟩
      have h₂ := LocalisedSetting.spacingAt_le_mul_exp (𝔖 := 𝔖) (δ := δ) hlog' x z
      rw [← hE] at h₂
      have hE₀ : 0 ≤ E := by rw [hE]; exact (Real.exp_pos _).le
      have hE₃ : E ^ 3 ≤ Real.exp (δ / 2 * 𝔖.D'.siteDist x z) := by
        rw [hE, ← Real.exp_nat_mul]
        refine Real.exp_le_exp.2 ?_
        have h₃ := mul_nonneg hδ (𝔖.D'.siteDist_nonneg x z)
        push_cast
        linarith only [h₃]
      calc 𝔖.D'.spacingAt z ^ 3 * ‖F κ (z.cast hn)‖
          ≤ (S.L * E * 𝔖.D'.spacingAt x) ^ 3 * (M / 𝔖.D.spacingAt x ^ 3) :=
            mul_le_mul (pow_le_pow_left₀ (𝔖.D'.spacingAt_pos z).le h₂ 3) h₁ (norm_nonneg _) (by positivity)
        _ = (S.L : ℝ) ^ 3 * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ 3 * M * E ^ 3 := by
            rw [div_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hE₃ (by positivity)
  rw [Nat.cast_ofNat, ← hyx, hL₁] at key
  exact key

/-- The lattice spacing of the operators. -/
theorem LocalisedSetting.aC_eq {S₁ : SeqDom} (hS₁ : S₁ = (𝔖.D'.reblock e₁ he₁).toSeqDom) :
    PairConcrete.aC S₁ = (S.spacing 0 : ℂ) := by
  subst hS₁
  exact congrArg Complex.ofReal (𝔖.D'.reblock e₁ he₁).a0_toSeqDom

/-- A source without the parts of the divergence form. -/
private theorem landauDivergenceCurrent_zero_zero {S₁ : SeqDom} (V : Config N (SequenceAverages.N0 S₁))
    (p : Form1 N (SequenceAverages.N0 S₁)) : landauDivergenceCurrent V 0 0 p = p := by
  have h := map_zero (landauDivergenceCurrentL V)
  have h₁ : landauDivergenceCurrent V 0 0 p = landauDivergenceCurrent V 0 0 0 + p := by
    unfold landauDivergenceCurrent; rw [add_zero]
  have h₂ : landauDivergenceCurrent V 0 0 0 = 0 := h
  rw [h₁, h₂, zero_add]

/-- The local Hölder norm of the function `0`. -/
private theorem landauLocalHolderNorm_zero {S₁ : SeqDom} {ι : Type} [Finite ι]
    (V : Config N (SequenceAverages.N0 S₁)) {w : Bp S₁ → ℝ} (hw : ∀ y, 0 ≤ w y) (β σ : ℝ) :
    landauLocalHolderNorm V w β σ (0 : ι → Site (SequenceAverages.N0 S₁) → Matrix (Fin N) (Fin N) ℂ) ≤ 0 := by
  have h := landauLocalHolderNorm_smul V w β σ 0
    (0 : ι → Site (SequenceAverages.N0 S₁) → Matrix (Fin N) (Fin N) ℂ)
  rw [norm_zero, zero_mul] at h
  refine le_of_eq (Eq.trans ?_ h)
  congr 1
  funext i z
  simp

/-- **The bound of `𝒞` on a source of values** in a weight of a rate `r ≤ θ/2`. -/
theorem HasBaseOperators.remainder_value_le {S₁ : SeqDom} {L : ℕ} {C : BaseConstants N L}
    {ΩD : Set (Tor (ellT S₁.L S₁.mT))} {U : Config N (SequenceAverages.N0 S₁)}
    {X J : Form1 N (SequenceAverages.N0 S₁)} {α₁ β γ r : ℝ} {w : Bp S₁ → ℝ}
    (h : HasBaseOperators hG C S₁ ΩD U X J α₁ β γ) (hr₀ : 0 ≤ r) (hr : r ≤ C.θ / 2)
    (hw : landauWeightOfRate r w) (p : Form1 N (SequenceAverages.N0 S₁)) :
    retainedDivergenceOperatorResponseNorm (AverageHolo.moveC U (truncD S₁ (S₁.ef ⁻¹' ΩD) X)) w β
        (responseRemainder hG ΩD (AverageHolo.moveC U (truncD S₁ (S₁.ef ⁻¹' ΩD) X)) J p) ≤
      2 * C.Bd * (1 + C.Bd * retainedAverageWeightLoss S₁ C.P.rate) * landauValueNorm w (-3) p := by
  have h₁ := h.remainder_le hr₀ hr hw 0 0 p
  rw [landauDivergenceCurrent_zero_zero] at h₁
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · unfold retainedDivergenceOperatorSourceNorm
    have h₂ := landauLocalHolderNorm_zero (ι := Fin 4 × Fin 4)
      (AverageHolo.moveC U (truncD S₁ (S₁.ef ⁻¹' ΩD) X)) (fun y ↦ (hw.1 y).le) β (-2)
    have h₃ := landauLocalHolderNorm_zero (ι := Unit)
      (AverageHolo.moveC U (truncD S₁ (S₁.ef ⁻¹' ΩD) X)) (fun y ↦ (hw.1 y).le) β (-2)
    have h₄ : (fun i : Fin 4 × Fin 4 ↦ (0 : Form2 N (SequenceAverages.N0 S₁)) i.1 i.2) = 0 := rfl
    have h₅ : (fun _ : Unit ↦ (0 : Form0 N (SequenceAverages.N0 S₁))) = 0 := rfl
    rw [h₄, h₅]
    linarith only [h₂, h₃]
  · have hBd : 0 ≤ C.Bd := zero_le_one.trans C.one_le_Bd
    have hE : 0 ≤ retainedAverageWeightLoss S₁ C.P.rate := by unfold retainedAverageWeightLoss; positivity
    positivity

/-- The constant of the bound of `𝒞` is nonnegative. -/
theorem HasBaseOperators.remainder_constant_nonneg {S₁ : SeqDom} {L : ℕ} {C : BaseConstants N L}
    {ΩD : Set (Tor (ellT S₁.L S₁.mT))} {U : Config N (SequenceAverages.N0 S₁)}
    {X J : Form1 N (SequenceAverages.N0 S₁)} {α₁ β γ : ℝ} (_ : HasBaseOperators hG C S₁ ΩD U X J α₁ β γ) :
    0 ≤ 2 * C.Bd * (1 + C.Bd * retainedAverageWeightLoss S₁ C.P.rate) := by
  have hBd : 0 ≤ C.Bd := zero_le_one.trans C.one_le_Bd
  have hE : 0 ≤ retainedAverageWeightLoss S₁ C.P.rate := by unfold retainedAverageWeightLoss; positivity
  positivity

/-! ### The sources on the lattice of the operators -/

section Cast

variable {n n' : ℕ} [NeZero n] [NeZero n'] (h : n = n') (a : ℂ) (V : Config N n) (g : Form1 N n) (κ : Fin 4)
  (z : Site n)

omit [NeZero N] [NeZero n] [NeZero n'] in
private theorem curl_cast : Ds2 a (V.cast h) (D1 a (V.cast h) (g.cast h)) κ (z.cast h) =
    Ds2 a V (D1 a V g) κ z := by subst h; rfl

omit [NeZero N] [NeZero n] [NeZero n'] in
private theorem gradient_cast : D0 a (V.cast h) (Ds1 a (V.cast h) (g.cast h)) κ (z.cast h) =
    D0 a V (Ds1 a V g) κ z := by subst h; rfl

private theorem hess_cast : hessOp' a hG (V.cast h) (g.cast h) κ (z.cast h) = hessOp' a hG V g κ z := by
  subst h; rfl

end Cast

namespace LocalisedSetting.IsAffineFormAt

variable {L : ℕ} {C : BaseConstants N L} {βd t τ T δ α₁ β γ : ℝ} {U : SupportField G 𝔖.X}
  {W : Config N S.size} {A c g : Form1 N S.size} {x : Site S.size} {S₁ : SeqDom}
  {ΩD : Set (Tor (ellT S₁.L S₁.mT))} {U' V' : Config N (SequenceAverages.N0 S₁)}
  {X' J' g' : Form1 N (SequenceAverages.N0 S₁)} {y : Bp S₁}

/-- **The curl term**, seen from `x`. -/
theorem remainder_curl_le (hg : 𝔖.IsAffineFormAt G (U.extend 1).toConfig c x T g)
    (hS₁ : S₁ = (𝔖.D'.reblock e₁ he₁).toSeqDom) (hn : S.size = SequenceAverages.N0 S₁)
    (h : HasBaseOperators hG C S₁ ΩD U' X' J' α₁ β γ)
    (hV : AverageHolo.moveC U' (truncD S₁ (S₁.ef ⁻¹' ΩD) X') = V')
    (hV' : V' = (𝔖.cutConfig (U.extend 1).toConfig A).cast hn) (hg' : g' = g.cast hn)
    (hy : y.1 = SmallFieldBlocks.bc S₁.toDomSeq (x.cast hn))
    (hRM : S.L ≤ R * S.L ^ e) (hRM' : S.L ≤ R' * S.L ^ e') (hcol : 𝔖.D'.HasCollar 𝔖.Y) (hδ : 0 ≤ δ)
    (hδθ : δ ≤ C.θ) (hlog' : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e'))
    (h6 : 6 ≤ S.L ^ 𝔖.D.toDomSeq.sc x) (hT : 0 ≤ T) (hτ : 0 ≤ τ) (hτL : (S.L : ℝ) ^ 2 * τ ≤ 1 / 32)
    (hW : IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig A W) :
    retainedDivergenceOperatorResponseNorm V' (WalkFamilies.pfWeight S₁ (δ / 2) y) β
        (responseRemainder hG ΩD V' J' (innerCut1 S₁ (Ds2 (PairConcrete.aC S₁) V'
          (D1 (PairConcrete.aC S₁) V' g')))) ≤
      2 * C.Bd * (1 + C.Bd * retainedAverageWeightLoss S₁ C.P.rate) * (Real.exp (δ / 2 * (8 * S.L)) *
        ((S.L : ℝ) ^ 3 * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ 3 * (9600 * T))) := by
  have h₁ := h.remainder_value_le (r := δ / 2) (w := WalkFamilies.pfWeight S₁ (δ / 2) y) (by positivity)
    (by linarith only [hδθ]) (WalkFamilies.pfWeight_rate (by positivity) y)
    (innerCut1 S₁ (Ds2 (PairConcrete.aC S₁) V' (D1 (PairConcrete.aC S₁) V' g')))
  rw [hV] at h₁
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ h.remainder_constant_nonneg)
  exact landauValueNorm_innerCut1_le 𝔖 hS₁ hn hRM' hcol hδ hlog' hy (by positivity) fun κ z hz ↦ by
    rw [hV', hg', aC_eq hS₁, curl_cast]
    exact hg.norm_curl_le hRM h6 hT hτ hτL hW hz κ

/-- **The plaquette term**, seen from `x`. -/
theorem remainder_plaquettes_le (hg : 𝔖.IsAffineFormAt G (U.extend 1).toConfig c x T g)
    (hS₁ : S₁ = (𝔖.D'.reblock e₁ he₁).toSeqDom) (hn : S.size = SequenceAverages.N0 S₁)
    (h : HasBaseOperators hG C S₁ ΩD U' X' J' α₁ β γ)
    (hV : AverageHolo.moveC U' (truncD S₁ (S₁.ef ⁻¹' ΩD) X') = V')
    (hV' : V' = (𝔖.cutConfig (U.extend 1).toConfig A).cast hn) (hg' : g' = g.cast hn)
    (hy : y.1 = SmallFieldBlocks.bc S₁.toDomSeq (x.cast hn))
    (hRM : S.L ≤ R * S.L ^ e) (hRM' : S.L ≤ R' * S.L ^ e') (hcol : 𝔖.D'.HasCollar 𝔖.Y) (hδ : 0 ≤ δ)
    (hδθ : δ ≤ C.θ) (hlog' : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e'))
    (h6 : 6 ≤ S.L ^ 𝔖.D.toDomSeq.sc x) (hsize : 1 < S.size) (hT : 0 ≤ T) (ht : 0 ≤ t) (hτ : 0 ≤ τ)
    (hτL : (S.L : ℝ) ^ 2 * τ ≤ 1 / 32)
    (hsm : √N * ((S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ 2 * t + 10 * τ)) ≤ 1 / 512) (hU : IsReferenceField 𝔖 hG t U)
    (hW : IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig A W) :
    retainedDivergenceOperatorResponseNorm V' (WalkFamilies.pfWeight S₁ (δ / 2) y) β
        (responseRemainder hG ΩD V' J' (innerCut1 S₁ (hessOp' (PairConcrete.aC S₁) hG V' g'))) ≤
      2 * C.Bd * (1 + C.Bd * retainedAverageWeightLoss S₁ C.P.rate) * (Real.exp (δ / 2 * (8 * S.L)) *
        ((S.L : ℝ) ^ 3 * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ 3 * (10 * N * T))) := by
  have h₁ := h.remainder_value_le (r := δ / 2) (w := WalkFamilies.pfWeight S₁ (δ / 2) y) (by positivity)
    (by linarith only [hδθ]) (WalkFamilies.pfWeight_rate (by positivity) y)
    (innerCut1 S₁ (hessOp' (PairConcrete.aC S₁) hG V' g'))
  rw [hV] at h₁
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ h.remainder_constant_nonneg)
  haveI : NeZero S.size := ⟨by omega⟩
  exact landauValueNorm_innerCut1_le 𝔖 hS₁ hn hRM' hcol hδ hlog' hy (by positivity) fun κ z hz ↦ by
    rw [hV', hg', aC_eq hS₁, hess_cast]
    exact hg.norm_hessOp_le hRM h6 hsize hT ht hτ hτL hsm hU hW hz κ

/-- **The divergence term**, seen from `x`. -/
theorem remainder_divergence_le (hg : 𝔖.IsAffineFormAt G (U.extend 1).toConfig c x T g)
    (hS₁ : S₁ = (𝔖.D'.reblock e₁ he₁).toSeqDom) (hn : S.size = SequenceAverages.N0 S₁)
    (h : HasBaseOperators hG C S₁ ΩD U' X' J' α₁ β γ) (hU' : LatticeKappa.IsGField G U') (hβ : 0 < β)
    (hβ₁ : β < 1) (hV : AverageHolo.moveC U' (truncD S₁ (S₁.ef ⁻¹' ΩD) X') = V')
    (hV' : V' = (𝔖.cutConfig (U.extend 1).toConfig A).cast hn) (hg' : g' = g.cast hn)
    (hVmem : ∀ μ z, V' μ z ∈ G.complexified)
    (hy : y.1 = SmallFieldBlocks.bc S₁.toDomSeq (x.cast hn))
    (hRM : S.L ≤ R * S.L ^ e) (hRM' : S.L ≤ R' * S.L ^ e') (hcol : 𝔖.D'.HasCollar 𝔖.Y) (hδ : 0 ≤ δ)
    (hδθ : δ ≤ C.θ) (hlog' : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e'))
    (h6 : 6 ≤ S.L ^ 𝔖.D.toDomSeq.sc x) (hT : 0 ≤ T) (ht : 0 ≤ t) (hτ : 0 ≤ τ)
    (hτL : (S.L : ℝ) ^ 2 * τ ≤ 1 / 32)
    (hsm : √N * ((S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ 2 * t + 10 * τ)) ≤ 1 / 512) (hU : IsReferenceField 𝔖 hG t U)
    (hW : IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig A W) :
    retainedDivergenceOperatorResponseNorm V' (WalkFamilies.pfWeight S₁ (δ / 2) y) β
        (responseRemainder hG ΩD V' J' (D0 (PairConcrete.aC S₁) V'
          (RsD S₁ hG (fun _ ↦ True) logM V' 1 (S₁.ef ⁻¹' ΩD) (Gp S₁ hG (fun _ ↦ True) logM V' 1 (S₁.ef ⁻¹' ΩD)
            (Ds1 (PairConcrete.aC S₁) V' (innerCut1 S₁ (D0 (PairConcrete.aC S₁) V'
              (Ds1 (PairConcrete.aC S₁) V' g')))))))) ≤
      2 * C.Bd * (1 + C.Bd * retainedAverageWeightLoss S₁ C.P.rate) *
        (4 * (1 + 4 * retainedHolderNeighbourConstant S₁ C.P.rate *
            retainedGlobalBoundConstant S₁ C.P.rate (C.P.coefficient N)) *
          retainedGlobalSourceHolderConstant S₁ C.P.rate (C.P.coefficient N) (C.P.B_G_holder β) *
          (Real.exp (δ / 2 * (8 * S.L)) *
            ((S.L : ℝ) ^ 3 * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ 3 * (6450 * T)))) := by
  have hglie : ∀ μ z, g' μ z ∈ G.lieC := fun μ z ↦ by
    obtain ⟨z, rfl⟩ : ∃ z₀ : Site S.size, z₀.cast hn = z := ⟨Site.cast hn.symm z, Site.cast_cast_symm _ _⟩
    rw [hg', Form1.cast_apply_cast]; exact hg.mem_lieC μ z
  have hD : ∀ (μ : Fin 4) (l : Form0 N (SequenceAverages.N0 S₁)), (∀ z, l z ∈ G.lieC) →
      ∀ z, Dfw (PairConcrete.aC S₁) V' μ l z ∈ G.lieC := fun μ l hl z ↦
    (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem
      (GaugeGroup.Ad_mem_lieC hG (hVmem μ z) (hl _)) (hl z))
  have hdiv : ∀ z, Ds1 (PairConcrete.aC S₁) V' g' z ∈ G.lieC := fun z ↦
    (G.lieCSubmodule hG).sum_mem fun μ _ ↦ by
      have hval : V'.val ⟨z, μ, false⟩ = (V' μ (z - unit _ μ))⁻¹ := by simp [Config.val]
      rw [Dbw_eq_neg_Ad_Dfw, hval]
      exact (G.lieCSubmodule hG).neg_mem (GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem (hVmem μ _))
        (hD μ (g' μ) (hglie μ) _))
  have h₁ := h.remainder_gradient_le hU' hβ hβ₁ (r := δ / 2) (w := WalkFamilies.pfWeight S₁ (δ / 2) y)
    (by positivity) (by linarith only [hδθ]) (WalkFamilies.pfWeight_rate (by positivity) y)
    (ν := innerCut1 S₁ (D0 (PairConcrete.aC S₁) V' (Ds1 (PairConcrete.aC S₁) V' g')))
    (fun μ z ↦ by
      by_cases hz : (μ, z) ∈ RetainedVariational.supportInteriorBonds S₁
      · rw [innerCut1_apply_of_mem _ hz]; exact hD μ _ hdiv z
      · have h₂ : innerCut1 S₁ (D0 (PairConcrete.aC S₁) V' (Ds1 (PairConcrete.aC S₁) V' g')) μ z = 0 :=
          Set.indicator_of_notMem (s := {z | (μ, z) ∈ RetainedVariational.supportInteriorBonds S₁}) hz _
        rw [h₂]; exact (G.lieCSubmodule hG).zero_mem)
  rw [hV] at h₁
  obtain ⟨hBβ, -, -⟩ := h.sources hU' hβ hβ₁
    (w := WalkFamilies.pfWeight S₁ 0 y) (WalkFamilies.weight_rate_mono (by have := C.rate_pos; positivity)
      (WalkFamilies.pfWeight_rate le_rfl y))
  have hB₀ := C.coefficient_nonneg
  refine h₁.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ?_) h.remainder_constant_nonneg)
  · exact landauValueNorm_innerCut1_le 𝔖 hS₁ hn hRM' hcol hδ hlog' hy (by positivity) fun κ z hz ↦ by
      rw [hV', hg', aC_eq hS₁, gradient_cast]
      exact hg.norm_gradient_divergence_le hRM h6 hT ht hτ hτL hsm hU hW hz κ
  · unfold retainedGlobalSourceHolderConstant retainedGlobalBoundConstant retainedHolderNeighbourConstant
      Summation.ContSeq.c1
    positivity

end LocalisedSetting.IsAffineFormAt

end CoreLean.WilsonLoop
