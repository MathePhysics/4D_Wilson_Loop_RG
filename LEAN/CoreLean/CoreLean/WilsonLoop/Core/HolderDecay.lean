module

public import CoreLean.WilsonLoop.Core.HolderDecayInterior
public import CoreLean.WilsonLoop.Core.ComparisonMap
public import CoreLean.WilsonLoop.Core.PairSpaceGauge
public import CoreLean.WilsonLoop.Core.TwoMovesCurl
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.UnitsConj
public import CoreLean.SA2d

/-!
# Decay in the Hölder bound of the relative form

Core, `lem:two-moves-comparison`, `prop:third-configuration` and `eq:link-product`.
The interior estimate is applied to the difference of the two fields.
The first field contributes only to the coefficient of this difference.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticePaths Transports LatticeKappa AverageHolo RetainedVariational SequenceIndex

variable {N : ℕ} {G : GaugeGroup N} {S : Scales}
  {e R f P : ℕ} {he : e ≤ S.mT} {hf : f ≤ S.mT}
  {D : DomainSeq S e he R} {E : DomainSeq S f hf P}
  {T : Finset (Site S.size)} {x : Site S.size} {U V₂ : Config N S.size}
  {A H : Form1 N S.size} {u : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {β m : ℝ}

/-- The two fields and the first transformation of `lem:two-moves-comparison`,
with the interior gauge of the real centre. -/
def DomainSeq.HasRelativeDecay (D : DomainSeq S e he R) (G : GaugeGroup N)
    (T : Finset (Site S.size)) (V₂ : Config N S.size) (H : Form1 N S.size) (m : ℝ)
    (κ : Site S.size → ℝ) : Prop :=
  ∃ (V : GField G S.size) (H₁ H₂ : Form1 N S.size)
    (w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
    H = DomainSeq.relativeForm S T H₁ H₂ w ∧
    EqOnBondsIn T V₂ ((expMul (S.spacing 0 : ℂ) H₁ V.toConfig).gauge w) ∧
    (∀ y ∈ T, ‖(w y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 1 / 4) ∧
    (∀ y, comparisonFieldSize V H₁ (D.spacingAt y) y ≤ m) ∧
    (∀ x ∈ T, ∀ y, dinf y x ≤ 4 * S.L ^ D.toDomSeq.sc x →
      comparisonFieldSize V (H₂ - H₁) (D.spacingAt y) y ≤ min (8 * m) (κ x)) ∧
    ∀ x, 16 * S.L ^ D.toDomSeq.sc x ≤ S.size ∧
      (2 ≤ D.toDomSeq.sc x →
        HasSmallGauge G (S.spacing 0) V.toConfig x (S.L ^ D.toDomSeq.sc x))

section

open SpaceStability
variable [NeZero N] {c : Form1 N S.size} {a τ : ℝ} {z : Site S.size}

private theorem decayUnitChange (hU : IsGField G U) (ha : S.spacing 0 ≤ a) (hτ : τ ≤ 1 / 32)
    (hA : ∀ μ, a * ‖A μ x‖ ≤ τ) :
    |unitNorm (expMul (S.spacing 0 : ℂ) A U) c a x - unitNorm U c a x| ≤
      8 * τ * unitNorm U c a x := by
  have h₀ := S.spacing_pos 0
  have ha' := h₀.trans_le ha
  have hτ₀ : 0 ≤ τ := (by positivity : (0 : ℝ) ≤ a * ‖A 0 x‖).trans (hA 0)
  have hN : 0 ≤ unitNorm U c a x := unitNorm_nonneg ha'.le
  unfold unitNorm at hN ⊢
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg a)]
  refine (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (sq_nonneg a)).trans ?_
  rw [← le_div_iff₀' (by positivity)]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ⟨μ, ν⟩ ↦ ?_
  have hc' := mul_norm_add_unit_le (c := c) (x := x) hU ha μ ν
  have hE := efun_bound h₀ (Z := A μ x) (((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans
    (hA μ)).trans hτ) (Ad (U μ x) (c ν (x + unit _ μ)))
  rw [G.opNorm_Ad (hU μ x)] at hE
  rw [Pi.sub_apply, gradU_expMul, add_sub_cancel_left, le_div_iff₀' (by positivity)]
  calc _ ≤ a ^ 2 * (8 * ‖A μ x‖ * ‖c ν (x + unit _ μ)‖) := by gcongr
    _ = 8 * (a * ‖A μ x‖) * (a * ‖c ν (x + unit _ μ)‖) := by ring
    _ ≤ 8 * τ * unitNorm U c a x := by gcongr; exact hA μ

omit [NeZero N] in
/-- Estimate the change of path transport directly in the unit used
in the interior estimate. -/
private theorem decayPath (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    {γ : List (Bond S.size)} (hγ : IsShortest x z γ) (hd : S.spacing 0 * d1 x z ≤ a)
    (hA : ∀ p, d1 x p ≤ d1 x z → unitNorm U A a p ≤ τ) (hτ : τ ≤ 1 / 32)
    (Z : Matrix (Fin N) (Fin N) ℂ) :
    ‖Ad ((expMul (S.spacing 0 : ℂ) A U).hol γ) Z - Ad (U.hol γ) Z‖ ≤
      12 * (S.spacing 0 * d1 x z / a * τ) * ‖Z‖ := by
  have ha₀ := S.spacing_pos 0
  have ha' := ha₀.trans_le ha
  have ht := (unitNorm_nonneg ha'.le).trans (hA x (by simp [d1_self]))
  let ε := S.spacing 0 / a * τ
  have he : ε ≤ 1 / 32 := (mul_le_of_le_one_left ht ((div_le_one ha').2 ha)).trans hτ
  have key (μ p) (hp : d1 x p ≤ d1 x z) : ‖(S.spacing 0 : ℂ) • A μ p‖ ≤ ε := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha₀.le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((mul_norm_le_unitNorm ha'.le μ).trans (hA p hp)) (by positivity : 0 ≤ S.spacing 0 / a))
    exact le_of_eq (by field_simp)
  have hY (b) (hb : b ∈ γ) : ‖Yb U ((S.spacing 0 : ℂ) • A) b‖ ≤ ε := by
    obtain ⟨h₁, h₂⟩ := between_of_shortest hγ b hb
    obtain ⟨p, μ, σ⟩ := b
    cases σ with
    | true =>
      rw [Yb, ite_eq_left rfl]
      exact key μ p (by simpa using Nat.le.intro h₁)
    | false =>
      simp only [Yb, Bool.false_eq_true, ↓reduceIte, norm_neg,
        G.opNorm_Ad (G.carrier.inv_mem (hU _ _))]
      exact key μ (p - unit _ μ) (by simpa [Bond.plus] using Nat.le.intro h₂)
  have hlen : (γ.length : ℝ) = d1 x z := by exact_mod_cast hγ.2.2
  have hl : γ.length * ε = S.spacing 0 * d1 x z / a * τ := by
    rw [hlen]
    unfold ε
    ring
  have hsmall : 6 * γ.length * ε ≤ 1 / 2 := by
    rw [mul_assoc, hl]
    linarith only [(mul_le_of_le_one_left ht ((div_le_one ha').2 hd)).trans hτ]
  have h := WalkFamilies.norm_Ad_hol_move_sub_le G U ((S.spacing 0 : ℂ) • A)
    (by unfold ε; positivity) he γ (fun b _ ↦ hU.val_mem b) hY hsmall Z
  rw [mul_assoc (12 : ℝ) _ ε, hl] at h
  have eq : expMul (S.spacing 0 : ℂ) A U = moveC U ((S.spacing 0 : ℂ) • A) := by
    funext μ y
    simp only [moveC, expMul, Pi.smul_apply, mul_smul]
  rw [eq]
  exact h

private theorem decayGradient (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (hτ : τ ≤ 1 / 32) {γ : List (Bond S.size)} (hγ : IsShortest x z γ)
    (hd : S.spacing 0 * d1 x z ≤ a) (hA : ∀ p, d1 x p ≤ d1 x z → unitNorm U A a p ≤ τ)
    (hc : ∀ p, d1 x p ≤ d1 x z → unitNorm U c a p ≤ m) :
    a ^ 2 * |gradIncrement (expMul (S.spacing 0 : ℂ) A U) c x z γ - gradIncrement U c x z γ| ≤
      47 * τ * m * (S.spacing 0 * d1 x z / a) := by
  have h₀ := S.spacing_pos 0
  have ha' := h₀.trans_le ha
  have hx : d1 x x ≤ d1 x z := by simp [d1_self]
  have hτ₀ : 0 ≤ τ := (unitNorm_nonneg ha'.le).trans (hA x hx)
  have hm : 0 ≤ m := (unitNorm_nonneg ha'.le).trans (hc x hx)
  let W := expMul (S.spacing 0 : ℂ) A U
  let δ : ℝ := S.spacing 0 * d1 x z / a
  rw [← le_div_iff₀' (by positivity)]
  refine (abs_norm_sub_norm_le _ _).trans ((pi_norm_le_iff_of_nonneg (by positivity)).2
    fun i ↦ ?_)
  rw [le_div_iff₀' (by positivity)]
  have h₁ := sq_mul_norm_transport_gradU_expMul_sub_sub_le hU ha hτ hγ hA hc i
  have h₂ := decayPath hU ha hγ hd hA hτ (gradU (S.spacing 0 : ℂ) W c i z)
  have h₃ : a ^ 2 * ‖gradU (S.spacing 0 : ℂ) W c i z‖ ≤ 5 / 4 * m :=
    (sq_mul_norm_gradU_expMul_le hU ha hτ (hA z le_rfl) (hc z le_rfl) i).trans (by gcongr; linarith)
  have e : ((fun i ↦ Ad (W.hol γ) (gradU (S.spacing 0 : ℂ) W c i z) -
        gradU (S.spacing 0 : ℂ) W c i x) - fun i ↦ Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U c i z) -
          gradU (S.spacing 0 : ℂ) U c i x) i =
      (Ad (W.hol γ) (gradU (S.spacing 0 : ℂ) W c i z) -
        Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) W c i z)) +
      (Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) W c i z) - gradU (S.spacing 0 : ℂ) W c i x -
        (Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U c i z) - gradU (S.spacing 0 : ℂ) U c i x)) := by
    rw [Pi.sub_apply]
    abel
  rw [e]
  calc _ ≤ a ^ 2 * (12 * (δ * τ) * ‖gradU (S.spacing 0 : ℂ) W c i z‖) + 32 * τ * m * δ := by
        refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg a)).trans ?_
        rw [mul_add]
        gcongr
    _ = 12 * (δ * τ) * (a ^ 2 * ‖gradU (S.spacing 0 : ℂ) W c i z‖) + 32 * τ * m * δ := by ring
    _ ≤ 12 * (δ * τ) * (5 / 4 * m) + 32 * τ * m * δ := by gcongr
    _ = _ := by ring

end

/-- The cost of changing the background in the second inequality of
`eq:link-product`, in either direction. -/
private theorem decayBackground [NeZero N] {j : ℕ} {z : Site S.size}
    {γ : List (Bond S.size)} (hU : IsGField G U) (hβ : β ≤ 1) (hm : 0 ≤ m)
    (hA : ∀ y, d1 x y ≤ S.L ^ j → unitNorm U A (S.spacing j) y ≤ 1 / 32)
    (hH : ∀ y, d1 x y ≤ S.L ^ j → unitNorm U H (S.spacing j) y ≤ m)
    (hz : d1 x z ≤ S.L ^ j) (hγ : IsShortest x z γ) :
    S.spacing j * S.spacing j *
      |gradIncrement (expMul (S.spacing 0 : ℂ) A U) H x z γ - gradIncrement U H x z γ| ≤
      47 / 32 * m * ((d1 x z : ℝ) / S.L ^ j) ^ β := by
  have h₀ := S.spacing_pos 0
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hd : (d1 x z : ℝ) ≤ (S.L : ℝ) ^ j := by exact_mod_cast hz
  have he : S.spacing 0 * d1 x z ≤ S.spacing j := by
    rw [Scales.spacing_eq_pow_mul j, mul_comm]
    gcongr
  rw [← sq]
  refine (decayGradient hU (S.spacing_monotone (Nat.zero_le _))
    le_rfl hγ he (fun y hy ↦ hA y (hy.trans hz)) (fun y hy ↦ hH y (hy.trans hz))).trans ?_
  rw [show (47 : ℝ) * (1 / 32) = 47 / 32 by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Scales.spacing_eq_pow_mul j, mul_comm (S.spacing 0), mul_div_mul_right _ _ h₀.ne']
  exact Real.self_le_rpow_of_le_one (by positivity) ((div_le_one (by positivity)).2 hd) hβ

/-- On a unit cube only the adjoint action at the initial site enters
the transformation of the transported gradient. -/
private theorem decayTransport {V : Config N S.size} {B : Form1 N S.size}
    (h : IsLinkBound V (E.spacingAt x) (E.toDomSeq.sc x) β x H m)
    (he : EqOnBondsIn (E.unitCube x) U (V.gauge u))
    (hb : ∀ μ y, y ∈ E.unitCube x → B μ y = Ad (u y) (H μ y))
    (hu : ∀ y ∈ E.unitCube x, ∀ Z, ‖Ad (u y) Z‖ ≤ 8 * ‖Z‖) :
    IsLinkBound U (E.spacingAt x) (E.toDomSeq.sc x) β x B (8 * m) := by
  have hx := DomainSeq.self_mem_unitCube (D := E) x
  have star (z) (hz : d1 x z ≤ S.L ^ E.toDomSeq.sc x) :
      z ∈ E.unitCube x ∧ ∀ μ, z + unit _ μ ∈ E.unitCube x := by
    have hd := (dinf_comm z x).trans_le ((dinf_le_d1 x z).trans hz)
    exact ⟨DomainSeq.mem_unitCube_of_dinf_le_succ (hd.trans (Nat.le_succ _)),
      fun μ ↦ DomainSeq.mem_unitCube_of_dinf_le_succ ((dinf_triangle _ z x).trans
        (by have := dinf_add_unit z μ; omega))⟩
  have grad (z) (hz : d1 x z ≤ S.L ^ E.toDomSeq.sc x) (i : Fin 4 × Fin 4) :
      gradU (S.spacing 0 : ℂ) (V.gauge u) B i z =
        Ad (u z) (gradU (S.spacing 0 : ℂ) V H i z) := by
    rw [← gradU_gauge]
    simp only [gradU, Dfw, hb _ _ (star z hz).1, hb _ _ ((star z hz).2 _), AdF1]
  have bound {ι : Type} [Fintype ι] (y) (hy : y ∈ E.unitCube x)
      (F : ι → Matrix (Fin N) (Fin N) ℂ) : ‖fun i ↦ Ad (u y) (F i)‖ ≤ 8 * ‖F‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
      (hu y hy _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm F i) (by norm_num))
  constructor
  · intro z hz
    obtain ⟨hz₁, hz₂⟩ := star z hz
    rw [unitNorm_congr he hz₁ hz₂, unitNorm]
    simp only [hb _ _ hz₁, grad z hz]
    have ha := E.spacingAt_pos x
    refine (add_le_add (mul_le_mul_of_nonneg_left (bound z hz₁ (fun μ ↦ H μ z)) ha.le)
      (mul_le_mul_of_nonneg_left (bound z hz₁ (fun i ↦ gradU (S.spacing 0 : ℂ) V H i z))
        (sq_nonneg _))).trans ?_
    have hv := h.1 z hz
    unfold unitNorm at hv
    linarith only [hv]
  · intro z hz γ hγ
    rw [gradIncrement_congr he subset_rfl hγ hz, gradIncrement]
    simp only [grad z hz, grad x (by simp [d1_self]), Ad_hol_gauge_sub hγ.isPathFromTo]
    refine (mul_le_mul_of_nonneg_left (bound x hx (fun i ↦
      Ad (V.hol γ) (gradU (S.spacing 0 : ℂ) V H i z) - gradU (S.spacing 0 : ℂ) V H i x))
      (mul_nonneg (E.spacingAt_pos x).le (S.spacing_pos _).le)).trans ?_
    rw [mul_left_comm, mul_assoc (8 : ℝ)]
    exact mul_le_mul_of_nonneg_left (h.2 z hz γ hγ) (by norm_num)

private theorem decayTransfer [NeZero N] {j : ℕ} (hU : IsGField G U)
    (hβ : β ≤ 1) (hm : 0 ≤ m)
    (hA : ∀ y, d1 x y ≤ S.L ^ j → unitNorm U A (S.spacing j) y ≤ 1 / 32)
    (h : IsLinkBound U (S.spacing j) j β x H m) :
    IsLinkBound (expMul (S.spacing 0 : ℂ) A U) (S.spacing j) j β x H (3 * m) := by
  have ha := S.spacing_pos j
  constructor
  · intro y hy
    have hchange := decayUnitChange (c := H) hU (S.spacing_monotone (Nat.zero_le j))
      (le_refl (1 / 32)) (fun μ ↦ (mul_norm_le_unitNorm ha.le μ).trans (hA y hy))
    linarith only [h.1 y hy, hm, (abs_le.1 hchange).2]
  · intro z hz γ hγ
    have hd := decayBackground hU hβ hm hA h.1 hz hγ
    have hd' := (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg ha.le ha.le)).trans hd
    rw [mul_sub] at hd'
    linarith only [hd', h.2 z hz γ hγ, show 0 ≤ m * ((d1 x z : ℝ) / S.L ^ j) ^ β by positivity]

private theorem decayBack [NeZero N] {j : ℕ} (hU : IsGField G U)
    (hβ : β ≤ 1) (hm : 0 ≤ m)
    (hA : ∀ y, d1 x y ≤ S.L ^ j → unitNorm U A (S.spacing j) y ≤ 1 / 32)
    (h : IsLinkBound (expMul (S.spacing 0 : ℂ) A U) (S.spacing j) j β x H (96 * m)) :
    IsLinkBound U (S.spacing j) j β x H (320 * m) := by
  have ha := S.spacing_pos j
  have hb (y) (hy : d1 x y ≤ S.L ^ j) : unitNorm U H (S.spacing j) y ≤ 144 * m := by
    have hchange := decayUnitChange (c := H) hU (S.spacing_monotone (Nat.zero_le j))
      (le_refl (1 / 32)) (fun μ ↦ (mul_norm_le_unitNorm ha.le μ).trans (hA y hy))
    linarith only [h.1 y hy, hm, (abs_le.1 hchange).1]
  refine ⟨fun y hy ↦ (hb y hy).trans (by linarith only [hm]), fun z hz γ hγ ↦ ?_⟩
  have hd := decayBackground hU hβ (by positivity) hA hb hz hγ
  have hd' := (mul_le_mul_of_nonneg_left (neg_le_abs _) (mul_nonneg ha.le ha.le)).trans hd
  rw [neg_sub, mul_sub] at hd'
  linarith only [hd', h.2 z hz γ hγ, show 0 ≤ m * ((d1 x z : ℝ) / S.L ^ j) ^ β by positivity]

/-- The two inequalities of `eq:link-product` with the cost of the difference
on the interior ball of the common sequence. -/
theorem DomainSeq.HasRelativeDecay.isLinkBound_decay [NeZero N] [NeZero R]
    {κ : Site S.size → ℝ} {d : ℝ} (h : D.HasRelativeDecay G T V₂ H m κ)
    (hRM : 4 * S.L ≤ R * S.L ^ e) (hm : 0 ≤ m) (hd : κ x ≤ d) (hd₀ : 0 ≤ d)
    (hβ : 0 < β) (hβ₁ : β < 1)
    (hs : 8 * holderDecayCost S β m < 1 / 256)
    (hU : IsGField G U) (hX : D.unitCube x ⊆ T)
    (heq : EqOnBondsIn (D.unitCube x) V₂ ((expMul (S.spacing 0 : ℂ) A U).gauge u))
    (hu : ∀ y ∈ D.unitCube x, ∀ Z, ‖Ad (u y)⁻¹ Z‖ ≤ 4 * ‖Z‖)
    (hA : ∀ y, d1 x y ≤ S.L ^ D.toDomSeq.sc x → unitNorm U A (D.spacingAt x) y ≤ 1 / 32) :
    IsLinkBound U (D.spacingAt x) (D.toDomSeq.sc x) β x
      (AdF1 (fun y ↦ (u y)⁻¹) H) (327680 * holderDecayCost S β d) := by
  obtain ⟨V, H₁, H₂, w, rfl, hV, hw, h₁, h₂, hg⟩ := h
  have hx := hX (DomainSeq.self_mem_unitCube x)
  have ha := decayInterior hRM hm hβ hβ₁ (fun y _ ↦ h₁ y) (hg x).1 (hg x).2 le_rfl
  have hcost := holderDecayCost_nonneg (S := S) hβ hβ₁ hm
  have mono {p q : ℝ} (h : p ≤ q) : holderDecayCost S β p ≤ holderDecayCost S β q := by
    have := InteriorSchauder.CI_nonneg hβ hβ₁
    unfold holderDecayCost
    gcongr
  let r := min (8 * m) d
  have hp := holderDecayCost_nonneg (S := S) hβ hβ₁ (by unfold r; positivity : 0 ≤ r)
  have hs' : holderDecayCost S β r < 1 / 256 := by
    refine (mono (min_le_left _ _)).trans_lt ?_
    rwa [show holderDecayCost S β (8 * m) = 8 * holderDecayCost S β m by
      unfold holderDecayCost; ring]
  have hprod := holderRelative hRM hm (by unfold r; positivity) hβ hβ₁
    (by linarith only [hs, hcost]) hs' h₁
    (fun y hy ↦ (h₂ x hx y hy).trans (min_le_min le_rfl hd)) (hg x).1 (hg x).2
  have hbg := decayTransfer V.isGField_toConfig hβ₁.le (by positivity)
    (fun y hy ↦ (ha.1 y hy).trans (by linarith only [hs, hcost])) hprod
  have e : EqOnBondsIn (D.unitCube x) (expMul (S.spacing 0 : ℂ) A U)
      ((expMul (S.spacing 0 : ℂ) H₁ V.toConfig).gauge (u⁻¹ * w)) := by
    intro c hc
    have h := (heq c hc).symm.trans (hV c (bondsIn_mono hX hc))
    simp only [Pi.mul_apply, Pi.inv_apply, Config.gauge] at h ⊢
    have H := congrArg (fun t ↦ (u c.2)⁻¹ * t * u (c.2 + unit _ c.1)) h
    simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using H
  have hb : ∀ μ y, y ∈ D.unitCube x → AdF1 (fun y ↦ (u y)⁻¹)
      (relativeForm S T H₁ H₂ w) μ y =
        Ad ((u⁻¹ * w) y) (movedForm (S.spacing 0) H₂ (-H₁) μ y) := by
    intro μ y hy
    simp only [AdF1, relativeForm, ite_eq_left (hX hy), Pi.mul_apply, Pi.inv_apply, Ad_mul]
  have hu' (y) (hy : y ∈ D.unitCube x) (Z) : ‖Ad ((u⁻¹ * w) y) Z‖ ≤ 8 * ‖Z‖ := by
    rw [Pi.mul_apply, Pi.inv_apply, Ad_mul]
    have hn := Units.norm_mul_norm_inv_le_two (by simp) (w y) (hw y (hX hy))
    have hZ : ‖Ad (w y) Z‖ ≤ 2 * ‖Z‖ := by
      refine ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (norm_mul_le _ _) (norm_nonneg _))).trans ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)
    exact (hu y hy _).trans (by linarith only [hZ])
  have hrd : holderDecayCost S β r ≤ holderDecayCost S β d := mono (min_le_right _ _)
  refine (decayBack hU hβ₁.le (m := 1024 * holderDecayCost S β r)
    (by positivity) hA ((decayTransport hbg e hb hu').mono ?_)).mono ?_
  all_goals linarith only [hp, hrd]

end CoreLean.WilsonLoop

end
