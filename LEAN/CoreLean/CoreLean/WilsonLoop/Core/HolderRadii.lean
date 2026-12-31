module

public import CoreLean.WilsonLoop.Core.BaseStepLayer
public import CoreLean.WilsonLoop.Core.TwoMovesCurl
public import CoreLean.WilsonLoop.Core.HolderDecay
public import CoreLean.WilsonLoop.Core.BaseFormBounds
public import CoreLean.WilsonLoop.Core.ExplicitConditionsBridge

/-!
# The Hölder bound of the outer product in the layers of the label

Core, `prop:membership-chain` and `eq:link-product`. The two added fields
are measured in the unit of the reading layer. The argument may belong
to a higher layer, with a different radius.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths LatticeKappa Metric RetainedSmallField

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {U : Config N S.size}
  {A B E P : Form1 N S.size} {β k l h : ℝ} {j : ℕ} {x z : Site S.size}
  {γ : List (Bond S.size)}

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete

/-- Room for the two added fields at the scale of the label
(`eq:excess-hypothesis`). -/
def holderRadiiRoom (θ b : ℝ) (ρ₁ : ℕ → ℝ) (n i m : ℕ) (s : ℝ) : Prop :=
  s ≤ 1 / 65536 ∧
  (i = m → 32768 * (1 + ρ₁ i) * s ≤
    min (b * θ / 2) ((1 - θ) * (1 - b)) * 2⁻¹ ^ (n - m) * ρ₁ m) ∧
  (i < m → 32768 * (1 + ρ₁ i) * s ≤
    min (b * θ / 2) ((1 - θ) * (1 - b)) * ρ₁ i)

/-- The bound of the argument in the layer `m`, formed with the unit `a_i`, together with the two added fields is at most `t`. -/
def holderRadiiTarget (S : Scales) (θ b : ℝ) (ρ₁ : ℕ → ℝ) (n i m : ℕ) (s t : ℝ) : Prop :=
  s ≤ 1 / 65536 ∧ S.spacing i / S.spacing m * (θ * layerFactor b n m * ρ₁ m) + 32768 * (1 + ρ₁ i) * s ≤ t

/-- The room `eq:excess-hypothesis` gives the target of the scale of the label (`prop:membership-chain`). -/
theorem holderRadiiRoom.target {e R : ℕ} {he : e ≤ S.mT} [NeZero R] (D : DomainSeq S e he R)
    {i m n : ℕ} {θ b s : ℝ} {ρ₁ : ℕ → ℝ} (hs : holderRadiiRoom θ b ρ₁ n i m s) (hL : 28 ≤ S.L) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hb : 0 ≤ b) (hb₁ : b ≤ 1 / 4) (hρ : ∀ i, 0 ≤ ρ₁ i) (hgr : RadiusGrowth ρ₁) (hin : i ≤ n) (him : i ≤ m) :
    holderRadiiTarget S θ b ρ₁ n i m s (layerFactorPlus θ b n i * ρ₁ i) := by
  refine ⟨hs.1, ?_⟩
  rw [← D.sp_toSeqDom, ← D.sp_toSeqDom m]
  simpa only [lt_self_iff_false, ite_false] using
    layerFactor_mul_add_le (S := D.toSeqDom) (θ := θ) (β := b) (n := n) (j := n)
      (i := i) (m := m) (r := ρ₁) (t := 32768 * (1 + ρ₁ i) * s)
      hL hθ hθ₁ hb hb₁ hin le_rfl him hρ hgr hs.2.1 hs.2.2

/-- The product estimate with the radii of the layers (`eq:link-product`). -/
theorem holderRadiiProduct {e R : ℕ} {he : e ≤ S.mT} [NeZero R] (D : DomainSeq S e he R)
    {i m n : ℕ} {θ b t : ℝ} {ρ₁ : ℕ → ℝ} (hL : 28 ≤ S.L) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hb : 0 ≤ b) (hb₁ : b ≤ 1 / 4) (hρ : ∀ i, 0 ≤ ρ₁ i) (hgr : RadiusGrowth ρ₁)
    (hin : i ≤ n) (him : i ≤ m)
    (hU : IsGField G U) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hA : IsLinkBound U (S.spacing i) i β x A k)
    (hE : IsLinkBound U (S.spacing i) i β x E l)
    (hs : holderRadiiTarget S θ b ρ₁ n i m (k + l) t)
    (hB : ∀ y, d1 x y ≤ S.L ^ i → unitNorm U B (S.spacing i) y ≤ 1 / 2048)
    (hz : d1 x z ≤ S.L ^ i) (hγ : IsShortest x z γ)
    (hi : S.spacing m ^ 2 * gradIncrement U B x z γ ≤
      θ * layerFactor b n m * ρ₁ m * ((d1 x z : ℝ) / S.L ^ m) ^ β) :
    S.spacing i ^ 2 * gradIncrement U
      (movedForm (S.spacing 0) A (movedForm (S.spacing 0) E B)) x z γ ≤
      t * ((d1 x z : ℝ) / S.L ^ i) ^ β := by
  let r := S.spacing i / S.spacing m * (θ * layerFactor b n m * ρ₁ m)
  have hc : 0 ≤ layerFactor b n m := layerFactor_nonneg (hb₁.trans (by norm_num)) n m
  have hr : 0 ≤ r := mul_nonneg (div_nonneg (S.spacing_pos i).le (S.spacing_pos m).le)
    (mul_nonneg (mul_nonneg hθ hc) (hρ m))
  have room : r + 32768 * (1 + ρ₁ i) * (k + l) ≤ t := hs.2
  have hri : r ≤ ρ₁ i := by
    have hq : S.spacing i / S.spacing m * ρ₁ m ≤ ρ₁ i := by
      rw [← D.sp_toSeqDom, ← D.sp_toSeqDom m]
      simpa [layerFactorPlus, layerFactor] using
        layerFactor_mul_add_le (S := D.toSeqDom) (θ := 1) (β := 0) (n := n) (j := n)
          (i := i) (m := m) (r := ρ₁) (t := 0) hL zero_le_one le_rfl le_rfl
          (by norm_num) hin le_rfl him hρ hgr (by simp) (by simp)
    exact (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (hρ m) ((mul_le_of_le_one_left hc hθ₁).trans (layerFactor_le_one hb n m)))
      (div_nonneg (S.spacing_pos i).le (S.spacing_pos m).le)).trans hq
  have hu : S.spacing i ^ 2 * gradIncrement U B x z γ ≤ r * ((d1 x z : ℝ) / S.L ^ i) ^ β := by
    have H : S.spacing i ^ 2 * gradIncrement U B x z γ ≤
        r * ((d1 x z : ℝ) / S.L ^ m) ^ β := by
      unfold r
      rw [mul_assoc (_ / _), ← D.sp_toSeqDom, ← D.sp_toSeqDom m]
      exact sp_pow_mul_le_of_le (S := D.toSeqDom) (k := 2) (T := gradIncrement U B x z γ)
        (c := θ * layerFactor b n m * ρ₁ m * ((d1 x z : ℝ) / S.L ^ m) ^ β)
        him (by norm_num) gradIncrement_nonneg (by rw [D.sp_toSeqDom]; exact hi)
    have hL₁ : 1 ≤ (S.L : ℝ) := Nat.one_le_cast.2 S.L_pos
    refine H.trans (mul_le_mul_of_nonneg_left ?_ hr)
    gcongr
  have hx : d1 x x ≤ S.L ^ i := by simp [d1_self]
  have hk : 0 ≤ k := (unitNorm_nonneg (S.spacing_pos i).le).trans (hA.1 x hx)
  have hl : 0 ≤ l := (unitNorm_nonneg (S.spacing_pos i).le).trans (hE.1 x hx)
  refine (holderProduct (S := S) (j := i) (h := r) (B := B) hU hβ₁ hA hE hs.1 hr hB hz hγ hu).trans
    (mul_le_mul_of_nonneg_right (le_trans (add_le_add le_rfl ?_) room) (by positivity))
  gcongr

private theorem holderRadiiCast {D : SeqDom} {n q : ℕ} [NeZero q]
    (e : q = SequenceAverages.N0 D) {V : Config N q} {F : Form1 N q}
    {Ω : ℕ → Set (Tor (ellT D.L D.mT))} {Y : Set (Tor (ellT D.L D.mT))} {r : ℕ → ℝ} :
    HasHolderBound D β Ω n Y r (V.cast e) (Form1.cast e F) ↔
    ∀ i (x : Site q), InLayer D Ω n i (x.cast e) → ∀ μ ν z γ,
      (∀ y : Site q, d1 x y ≤ d1 x z → ∀ κ l, PlaqIn (RetainedSmallField.fineSet D Y) κ l (y.cast e)) →
      x ≠ z → d1 x z ≤ D.L ^ i → IsShortest x z γ →
      sp D.L D.k i ^ 2 * (((d1 x z : ℝ) / (D.L : ℝ) ^ i) ^ (-β) *
        ‖Ad (V.hol γ) (gradU (aC D) V F (μ,ν) z) - gradU (aC D) V F (μ,ν) x‖) ≤ r i := by
  subst e
  rfl

/-- The first form of the outer pair on the reading set, at a scale
`n' ≤ n` of `prop:membership-chain`, with given bounds `t_i`. -/
theorem holderRadiiBound [NeZero N] {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
    (D₀ : DomainSeq S e he R) {n n' : ℕ} {θ b : ℝ} {ρ₁ t : ℕ → ℝ}
    {Ω Ω' : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))}
    {Y Y' : Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))}
    (hn : n' ≤ n) (hL : 28 ≤ S.L) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hb : 0 ≤ b) (hb₁ : b ≤ 1 / 4)
    (hρ : ∀ i, 0 ≤ ρ₁ i) (hgr : RadiusGrowth ρ₁)
    (hU : IsGField G U) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (h0 : Ω 0 = Set.univ) (hY : Y' ⊆ Y)
    (hB : HasHolderBound D₀.toSeqDom β Ω n Y (fun m ↦ θ * layerFactor b n m * ρ₁ m)
      (U.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 B))
    (hstep : ∀ x : Site S.size, x.cast D₀.size_eq_N0 ∈ RetainedSmallField.fineSet D₀.toSeqDom Y' →
      ∀ i m, InLayer D₀.toSeqDom Ω' n' i (x.cast D₀.size_eq_N0) →
      InLayer D₀.toSeqDom Ω n m (x.cast D₀.size_eq_N0) →
      i ≤ m ∧ (∀ y, d1 x y ≤ S.L ^ i → unitNorm U B (S.spacing i) y ≤ 1 / 2048) ∧
      ∃ k l : ℝ, IsLinkBound U (S.spacing i) i β x A k ∧
        IsLinkBound U (S.spacing i) i β x E l ∧ holderRadiiTarget S θ b ρ₁ n i m (k + l) (t i)) :
    HasHolderBound D₀.toSeqDom β Ω' n' Y' t
      (U.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0
        (movedForm (S.spacing 0) A (movedForm (S.spacing 0) E B))) := by
  rw [holderRadiiCast (D := D₀.toSeqDom) D₀.size_eq_N0] at hB ⊢
  have ha : aC D₀.toSeqDom = (S.spacing 0 : ℂ) := congrArg _ D₀.a0_toSeqDom
  simp only [ha, D₀.sp_toSeqDom] at hB ⊢
  intro i x hi μ ν z γ hbox hne hd hγ
  obtain ⟨m,hm⟩ : ∃ m, InLayer D₀.toSeqDom Ω n m (x.cast D₀.size_eq_N0) :=
    (exists_inLayer (S := D₀.toSeqDom) (Ω := Ω) h0 n _).imp fun _ h ↦ h.1
  rcases hstep x (hbox x (by simp [d1_self]) μ ν).1 i m hi hm with
    ⟨him, hsize, k, l, hA, hE, hs⟩
  have hfin : RetainedSmallField.fineSet D₀.toSeqDom Y' ⊆ RetainedSmallField.fineSet D₀.toSeqDom Y :=
    Set.preimage_mono hY
  have hI : S.spacing m ^ 2 * gradIncrement U B x z γ ≤
      θ * layerFactor b n m * ρ₁ m * ((d1 x z : ℝ) / S.L ^ m) ^ β := by
    rw [gradIncrement, ← le_div_iff₀' (sq_pos_of_pos (S.spacing_pos m))]
    apply (pi_norm_le_iff_of_nonneg (by
      have hθb : 0 ≤ layerFactor b n m := layerFactor_nonneg (hb₁.trans (by norm_num)) n m
      have hr : 0 ≤ ρ₁ m := hρ m
      positivity)).2
    intro q
    rw [le_div_iff₀' (sq_pos_of_pos (S.spacing_pos m)), mul_comm _ (_ ^ β)]
    have hq : S.spacing m ^ 2 * (((d1 x z : ℝ) / (D₀.toSeqDom.L : ℝ) ^ m) ^ (-β) *
        ‖Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U B q z) - gradU (S.spacing 0 : ℂ) U B q x‖) ≤
        θ * layerFactor b n m * ρ₁ m := hB m x hm q.1 q.2 z γ
      (fun y hy κ l ↦ plaqIn_mono _ hfin (hbox y hy κ l)) hne
      (hd.trans (Nat.pow_le_pow_right S.L_pos him)) hγ
    rwa [mul_left_comm, term_le_iff hne D₀.toSeqDom.Lpos] at hq
  rw [mul_left_comm, term_le_iff hne D₀.toSeqDom.Lpos, mul_comm _ (t i)]
  exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm
    (fun r ↦ Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U
      (movedForm (S.spacing 0) A (movedForm (S.spacing 0) E B)) r z) -
      gradU (S.spacing 0 : ℂ) U (movedForm (S.spacing 0) A (movedForm (S.spacing 0) E B)) r x)
    (μ,ν)) (sq_nonneg _)).trans
      (holderRadiiProduct (S := S) (n := n) (i := i) (m := m) (ρ₁ := ρ₁) (t := t i) (B := B) D₀
        hL hθ hθ₁ hb hb₁ hρ hgr (hi.le.trans hn) him hU hβ hβ₁ hA hE hs hsize hd hγ hI)

/-- The common comparison before change of gauge, and the resulting
move on the reading bonds (`prop:third-configuration`). -/
def DomainSeq.HasOuterDecay {S : Scales} {e R : ℕ} {he : e ≤ S.mT} (D : DomainSeq S e he R)
    (G : GaugeGroup N) (T X : Finset (Site S.size)) (W₂ W : Config N S.size)
    (m : ℝ) (κ : Site S.size → ℝ) : Prop :=
  ∃ (V₂ : Config N S.size) (H : Form1 N S.size)
    (u : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
    D.HasRelativeDecay G T V₂ H m κ ∧ EqOnBondsIn T V₂ (W₂.gauge u) ∧
    (∀ x ∈ T, ∀ Z, ‖Ad (u x)⁻¹ Z‖ ≤ 4 * ‖Z‖) ∧
    EqOnBondsIn X W (expMul (S.spacing 0 : ℂ) (AdF1 (fun y ↦ (u y)⁻¹) H) W₂)


private theorem holderRadiiRead [NeZero N] {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
    (D₀ : DomainSeq S e he R) {n : ℕ} {r : ℕ → ℝ}
    {Ω : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))}
    {Y : Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))}
    {X : Finset (Site S.size)} (hY : Y = S.toTorus X) {W : Config N S.size}
    {F : Form1 N S.size}
    (hW : EqOnBondsIn X W (expMul (S.spacing 0 : ℂ) F U))
    (hF : ∀ d ∈ bondsIn X, S.spacing 0 * ‖F d.1 d.2‖ ≤ 1 / 2)
    (heq : EqOnBondsIn X W (expMul (S.spacing 0 : ℂ) A (expMul (S.spacing 0 : ℂ) E
      (expMul (S.spacing 0 : ℂ) B U))))
    (hs : ∀ d ∈ bondsIn X, S.spacing 0 * ‖A d.1 d.2‖ ≤ 1 / 1024 ∧
      S.spacing 0 * ‖E d.1 d.2‖ ≤ 1 / 1024 ∧ S.spacing 0 * ‖B d.1 d.2‖ ≤ 1 / 1024)
    (h : HasHolderBound D₀.toSeqDom β Ω n Y r (U.cast D₀.size_eq_N0)
      (Form1.cast D₀.size_eq_N0 (movedForm (S.spacing 0) A (movedForm (S.spacing 0) E B)))) :
    HasHolderBound D₀.toSeqDom β Ω n Y r (U.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 F) := by
  let J := movedForm (S.spacing 0) E B
  let M := movedForm (S.spacing 0) A J
  have eq (d) (hd : d ∈ bondsIn X) : F d.1 d.2 = M d.1 d.2 := by
    rcases hs d hd with ⟨ha, he, hb⟩
    have hj : S.spacing 0 * ‖J d.1 d.2‖ ≤ 1 / 256 :=
      (mul_norm_movedForm_le (S := S) (A := E) (A' := B) le_rfl he hb
        (by norm_num) (by norm_num)).trans (by norm_num)
    have hm : S.spacing 0 * ‖M d.1 d.2‖ ≤ 1 / 2 :=
      (mul_norm_movedForm_le (S := S) (A := A) (A' := J) le_rfl ha hj
        (by norm_num) le_rfl).trans (by norm_num)
    apply eq_of_expU_I_smul_eq (S.spacing_pos 0) (hF d hd) hm
    apply mul_right_cancel (b := U d.1 d.2)
    unfold M
    rw [expU_movedForm (S := S) (A := A) (A' := J) (ha.trans_lt (by norm_num)) (hj.trans_lt (by norm_num))]
    unfold J
    rw [expU_movedForm (S := S) (A := E) (A' := B) (he.trans_lt (by norm_num)) (hb.trans_lt (by norm_num))]
    simpa only [expMul, mul_assoc] using (hW d hd).symm.trans (heq d hd)
  rw [holderRadiiCast (D := D₀.toSeqDom) D₀.size_eq_N0] at h ⊢
  intro i x hi μ ν z γ hbox hne hd hγ
  have grad (y : Site S.size) (hy : d1 x y ≤ d1 x z) :
      gradU (aC D₀.toSeqDom) U F (μ,ν) y = gradU (aC D₀.toSeqDom) U M (μ,ν) y := by
    have hc : PlaqIn (RetainedSmallField.fineSet D₀.toSeqDom (S.toTorus X)) μ ν
        (y.cast D₀.size_eq_N0) := hY ▸ hbox y hy μ ν
    rcases plaqCorners_subset_iff.1 ((plaqIn_fineSet_cast_iff (D₀.ef_preimage_toTorus X)).1 hc)
      with ⟨h₁,h₂,h₃,h₄⟩
    rw [gradU, gradU, Dfw, Dfw, eq (ν,y) (mem_bondsIn.2 ⟨h₁,h₃⟩),
      eq (ν,y + unit _ μ) (mem_bondsIn.2 ⟨h₂,h₄⟩)]
  rw [grad z le_rfl, grad x (by simp [d1_self])]
  exact h i x hi μ ν z γ hbox hne hd hγ

/-- The outer bound for the second flow and the comparison with decay
(`prop:third-configuration`, `prop:membership-chain`). A small logarithm
of the output agrees on the reading bonds with the successive product. -/
theorem holderRadiiFlow [NeZero N] {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
    (D₀ : DomainSeq S e he R) {n : ℕ} {θ b : ℝ} {ρ₁ : ℕ → ℝ}
    {Ω Ω' : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))}
    {Y Y' : Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))}
    {Λ : ℕ → Finset (Site S.size)} {X T : Finset (Site S.size)}
    (hΩ : ∀ i, Ω' i = S.toTorus (Λ i)) (hY' : Y' = S.toTorus X)
    (hL : 28 ≤ S.L) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hb : 0 ≤ b) (hb₁ : b ≤ 1 / 4)
    (hρ : ∀ i, 0 ≤ ρ₁ i) (hgr : RadiusGrowth ρ₁)
    (h0 : Ω 0 = Set.univ) (h0' : Ω' 0 = Set.univ) (hY : Y' ⊆ Y)
    {e' R' : ℕ} {he' : e' ≤ S.mT} [NeZero R'] {D : DomainSeq S e' he' R'}
    {f f' P P' : ℕ} {hf : f ≤ S.mT} {hf' : f' ≤ S.mT} [NeZero P']
    {𝔖 : LocalisedSetting hf P hf' P'} {hG : G.LieInput} {ν : FlowNumbers}
    {Cfl cg : ℝ} {Cβ : ℝ → ℝ} {V : SupportField G 𝔖.X}
    {Z : MinimiserCentre G S} {t τ₀ : ℝ} {I : FlowArgument N S}
    {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hflow : 𝔖.IsCollarFlow hG ν Cfl cg Cβ V Z t τ₀ I E g)
    (hbase : IsBaseRep 𝔖 hG ν.βd τ₀ (V.extend 1).toConfig I.form I.config)
    (hδ : 0 ≤ ν.rate) (hC : 0 ≤ Cfl) (hp : S.L ≤ P * S.L ^ f)
    (hRM : 4 * S.L ≤ R' * S.L ^ e')
    (hX : ∀ x ∈ X, ∀ y, d1 x y ≤ S.L ^ 𝔖.D.toDomSeq.sc x → y ∈ 𝔖.Y)
    (hT : ∀ x ∈ X, D.unitCube x ⊆ T)
    (hD : ∀ x ∈ X, D.toDomSeq.sc x ≤ 𝔖.D'.toDomSeq.sc x)
    (hmargin : ∀ x ∈ X, D.unitCube x ⊆ 𝔖.Y) (hτ₀ : τ₀ ≤ 1 / 4096)
    (hsmall : (S.L : ℝ) ^ 2 * τ₀ ≤ 1 / 2048)
    {W : Config N S.size} {F : Form1 N S.size} {m₀ : ℝ} {κ : Site S.size → ℝ}
    (hrel : D.HasOuterDecay G T X (expMul (S.spacing 0 : ℂ) E I.config) W m₀ κ)
    (hm : 0 ≤ m₀) (hk : ∀ x ∈ X, 0 ≤ κ x)
    (hW : EqOnBondsIn X W (expMul (S.spacing 0 : ℂ) F (V.extend 1).toConfig))
    (hF : ∀ d ∈ bondsIn X, S.spacing 0 * ‖F d.1 d.2‖ ≤ 1 / 2) :
    let U := (V.extend 1).toConfig
    let β := (1 + ν.βd) / 2
    0 < β → β < 1 → 8 * holderDecayCost S β m₀ < 1 / 256 →
    HasHolderBound D₀.toSeqDom β Ω n Y (fun m ↦ θ * layerFactor b n m * ρ₁ m)
      (U.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 I.form) →
    (∀ x ∈ 𝔖.Y, 5 * (Cfl * 𝔖.linkSource ν.rate β U I.move I.exponent x) ≤ 1 / 512) →
    (∀ x ∈ X, ∀ i ≤ n, x ∈ layerOf Λ n X i →
      ∀ m, InLayer D₀.toSeqDom Ω n m (x.cast D₀.size_eq_N0) →
      i ≤ D.toDomSeq.sc x ∧ D.toDomSeq.sc x ≤ m ∧
      holderRadiiRoom θ b ρ₁ n i m
        (S.spacing i / D.spacingAt x * (327680 * holderDecayCost S β (κ x)) +
          S.spacing i / 𝔖.D'.spacingAt x *
            (5 * (Cfl * 𝔖.linkSource ν.rate β U I.move I.exponent x)))) →
    HasHolderBound D₀.toSeqDom β Ω' n Y' (fun i ↦ layerFactorPlus θ b n i * ρ₁ i)
      (U.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 F) := by
  intro U β hβ hβ₁ hs hB hsrc hlayer
  rcases hrel with ⟨V₂, H, u, hdecay, hV, hu, heq⟩
  let A := AdF1 (fun y ↦ (u y)⁻¹) H
  let J := movedForm (S.spacing 0) E I.form
  let l := fun x ↦ 5 * (Cfl * 𝔖.linkSource ν.rate β U I.move I.exponent x)
  let k := fun x ↦ 327680 * holderDecayCost S β (κ x)
  have hU : IsGField G U := (V.extend 1).isGField_toConfig
  have hXY : X ⊆ 𝔖.Y := fun x hx ↦ hX x hx x (by simp [d1_self])
  have hDX (x) (hx : x ∈ X) : D.toDomSeq.sc x ≤ 𝔖.D.toDomSeq.sc x :=
    (hD x hx).trans (𝔖.sc_le x)
  have hsize (x) (hx : x ∈ X) (y) (hy : d1 x y ≤ S.L ^ D.toDomSeq.sc x) :
      unitNorm U I.form (D.spacingAt x) y ≤ 1 / 2048 := by
    have hd : d1 x y ≤ S.L ^ 𝔖.D.toDomSeq.sc x :=
      hy.trans (Nat.pow_le_pow_right S.L_pos (hDX x hx))
    have ha : D.spacingAt x ≤ S.L * 𝔖.D.spacingAt y :=
      (S.spacing_monotone (hDX x hx)).trans (𝔖.D.spacingAt_le_mul_spacingAt (x := x)
        (p := y) hp ((dinf_comm y x).trans_le ((dinf_le_d1 x y).trans hd)))
    exact (unitNorm_le_sq_mul (S := S) (U := U) (c := I.form) (x := y)
      (D.spacingAt_pos x).le (𝔖.D.spacingAt_pos y).le (Nat.one_le_cast.2 S.L_pos) ha).trans
      ((mul_le_mul_of_nonneg_left (hbase.unitNorm_le y (hX x hx y hd)) (sq_nonneg _)).trans hsmall)
  have hE (x) (hx : x ∈ 𝔖.Y) : IsLinkBound U (𝔖.D'.spacingAt x) (𝔖.D'.toDomSeq.sc x) β x E (l x) :=
    hflow.isLinkBound_linkSource hδ hC hβ.le hx
  have hA (x) (hx : x ∈ X) : IsLinkBound U (D.spacingAt x) (D.toDomSeq.sc x) β x A (k x) := by
    have hsub : D.unitCube x ⊆ 𝔖.X := (hmargin x hx).trans 𝔖.Y_subset_X
    have hj : EqOnBondsIn (D.unitCube x) (expMul (S.spacing 0 : ℂ) E I.config)
        (expMul (S.spacing 0 : ℂ) J U) := by
      intro d hd
      have hy : d.2 ∈ 𝔖.Y := hmargin x hx (mem_bondsIn.1 hd).1
      have he : S.spacing 0 * ‖E d.1 d.2‖ < 1 / 4 :=
        (mul_norm_le_unitNorm (U := U) (c := E) (x := d.2) (S.spacing_pos 0).le d.1).trans_lt
          ((unitNorm_mono_unit (S.spacing_pos 0).le (S.spacing_monotone (Nat.zero_le _))).trans_lt
            (((hE d.2 hy).1 _ (by simp [d1_self])).trans_lt ((hsrc d.2 hy).trans_lt (by norm_num))))
      have hb' : S.spacing 0 * ‖I.form d.1 d.2‖ < 1 / 4 :=
        (mul_norm_le_unitNorm (U := U) (c := I.form) (x := d.2) (S.spacing_pos 0).le d.1).trans_lt
          ((unitNorm_mono_unit (S.spacing_pos 0).le (S.spacing_monotone (Nat.zero_le _))).trans_lt
            ((hbase.unitNorm_le d.2 hy).trans_lt (hτ₀.trans_lt (by norm_num))))
      rw [expMul, hbase.eq d (bondsIn_mono hsub hd), expMul, expMul, ← mul_assoc,
        ← expU_movedForm (S := S) (A := E) (A' := I.form) he hb']
    refine hdecay.isLinkBound_decay (x := x) (d := κ x) (β := β) (A := J) (u := u)
      hRM hm le_rfl (hk x hx) hβ hβ₁ hs hU (hT x hx)
      (fun b hb ↦ by rw [hV b (bondsIn_mono (hT x hx) hb), Config.gauge, Config.gauge, hj b hb])
      (fun y hy ↦ hu y (hT x hx hy)) ?_
    intro y hy
    have he : unitNorm U E (D.spacingAt x) y ≤ 1 / 512 :=
      (unitNorm_mono_unit (D.spacingAt_pos x).le (S.spacing_monotone (hD x hx))).trans
        (((hE x (hXY hx)).1 y (hy.trans (Nat.pow_le_pow_right S.L_pos (hD x hx)))).trans (hsrc x (hXY hx)))
    have hi : unitNorm U I.form (D.spacingAt x) y ≤ 1 / 2048 := hsize x hx y hy
    exact (unitNorm_movedForm_le (S := S) (a := D.spacingAt x) (A := E) (A' := I.form) hU
      (S.spacing_monotone (Nat.zero_le _)) he (hi.trans (by norm_num))).trans
        (by linarith only [he, hi])
  have hstep (x : Site S.size) (hx : x ∈ X) (i m : ℕ)
      (hi : InLayer D₀.toSeqDom Ω' n i (x.cast D₀.size_eq_N0))
      (hm' : InLayer D₀.toSeqDom Ω n m (x.cast D₀.size_eq_N0)) :
      i ≤ m ∧ (∀ y, d1 x y ≤ S.L ^ i → unitNorm U I.form (S.spacing i) y ≤ 1 / 2048) ∧
      ∃ k l : ℝ, IsLinkBound U (S.spacing i) i β x A k ∧
        IsLinkBound U (S.spacing i) i β x E l ∧ holderRadiiRoom θ b ρ₁ n i m (k + l) := by
    rw [funext hΩ] at hi
    rcases (D₀.inLayer_toTorus_iff (Ω := Λ) (j := n) (i := i) hx).1 hi with ⟨hin,hl⟩
    rcases hlayer x hx i hin hl m hm' with ⟨hiD,hDm,hr⟩
    exact ⟨hiD.trans hDm, fun y hy ↦
      (unitNorm_mono_unit (S.spacing_pos i).le (S.spacing_monotone hiD)).trans
        (hsize x hx y (hy.trans (Nat.pow_le_pow_right S.L_pos hiD))),
      _, _, (hA x hx).smallerUnit hβ.le hiD,
      (hE x (hXY hx)).smallerUnit hβ.le (hiD.trans (hD x hx)), hr⟩
  refine holderRadiiRead (S := S) (Ω := Ω') (Y := Y') (X := X) (A := A) (E := E)
    (B := I.form) (r := fun i ↦ layerFactorPlus θ b n i * ρ₁ i) D₀ hY' hW hF ?_ ?_ ?_
  · intro d hd
    rw [heq d hd, expMul, expMul, expMul, expMul, hbase.eq d (bondsIn_mono (hXY.trans 𝔖.Y_subset_X) hd)]
  · intro d hd
    have hx : d.2 ∈ X := (mem_bondsIn.1 hd).1
    obtain ⟨i,hi⟩ : ∃ i, InLayer D₀.toSeqDom Ω' n i (d.2.cast D₀.size_eq_N0) :=
      (exists_inLayer (S := D₀.toSeqDom) (Ω := Ω') h0' n _).imp fun _ h ↦ h.1
    obtain ⟨m,hmm⟩ : ∃ m, InLayer D₀.toSeqDom Ω n m (d.2.cast D₀.size_eq_N0) :=
      (exists_inLayer (S := D₀.toSeqDom) (Ω := Ω) h0 n _).imp fun _ h ↦ h.1
    rcases hstep d.2 hx i m hi hmm with ⟨-, hb', k', l', ha, he, hr⟩
    have hd₀ : d1 d.2 d.2 ≤ S.L ^ i := by simp [d1_self]
    have small {B : Form1 N S.size} {t : ℝ} (hv : unitNorm U B (S.spacing i) d.2 ≤ t) :
        S.spacing 0 * ‖B d.1 d.2‖ ≤ t :=
      (mul_le_mul_of_nonneg_right (S.spacing_monotone (Nat.zero_le i)) (norm_nonneg _)).trans
        ((mul_norm_le_unitNorm (S.spacing_pos i).le d.1).trans hv)
    have hk' : 0 ≤ k' := (unitNorm_nonneg (S.spacing_pos i).le).trans (ha.1 _ hd₀)
    have hl' : 0 ≤ l' := (unitNorm_nonneg (S.spacing_pos i).le).trans (he.1 _ hd₀)
    exact ⟨(small (ha.1 _ hd₀)).trans (by linarith only [hr.1, hl']),
      (small (he.1 _ hd₀)).trans (by linarith only [hr.1, hk']),
      (small (hb' _ hd₀)).trans (by norm_num)⟩
  · refine holderRadiiBound (S := S) (Ω := Ω) (Ω' := Ω') (Y := Y) (Y' := Y')
      (n := n) (n' := n) (t := fun i ↦ layerFactorPlus θ b n i * ρ₁ i) (A := A) (E := E) (B := I.form) (ρ₁ := ρ₁) D₀ le_rfl hL hθ hθ₁ hb hb₁ hρ hgr
      hU hβ.le hβ₁.le h0 hY hB ?_
    intro x hx i m hi hm'
    rw [hY'] at hx
    obtain ⟨him, hsz, k', l', ha, he, hr⟩ := hstep x ((D₀.ef_cast_mem_toTorus_iff (Y := X) (x := x)).1 hx) i m hi hm'
    exact ⟨him, hsz, k', l', ha, he, hr.target (D := D₀) hL hθ hθ₁ hb hb₁ hρ hgr hi.le him⟩

end CoreLean.WilsonLoop

end
