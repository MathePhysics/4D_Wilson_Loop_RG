module

public import CoreLean.WilsonLoop.Core.HolderRadii

/-!
# The second link in the outer Hölder estimate

Core, `eq:flow`, `eq:flow-holder-sources`, `prop:chain-excess` and
`eq:excess-hypothesis`. The modulus of the output has exponent
`(1 + βd) / 2` by the first part of the collar flow. Its source is
estimated with exponent `βd`, as in the estimate for the excess.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths LatticeKappa Metric RetainedSmallField
open Lattices SeqDom SequenceAverages PairConcrete

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {U : Config N S.size}
  {A B E : Form1 N S.size} {β : ℝ}

/-- The source bound in a ball of one unit gives a bound for the second
link in the localised spacing. The comparison of neighbouring units
costs at most `L²` (`eq:flow`). -/
theorem LocalisedSetting.IsCollarFlow.outerFlowBound [NeZero N]
    {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R']
    {𝔖 : LocalisedSetting he R he' R'} {hG : G.LieInput} {ν : FlowNumbers}
    {Cfl cg : ℝ} {Cβ : ℝ → ℝ} {V : SupportField G 𝔖.X}
    {Z : MinimiserCentre G S} {t τ₀ : ℝ} {I : FlowArgument N S}
    {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hf : 𝔖.IsCollarFlow hG ν Cfl cg Cβ V Z t τ₀ I E g)
    (hδ : 0 ≤ ν.rate) (hC : 0 ≤ Cfl) (hp : S.L ≤ R * S.L ^ e)
    {x : Site S.size} {σ : ℝ}
    (hx : ∀ y, d1 x y ≤ S.L ^ 𝔖.D.toDomSeq.sc x → y ∈ 𝔖.Y)
    (hs : ∀ y ∈ 𝔖.Y, d1 y x ≤ S.L ^ 𝔖.D.toDomSeq.sc x →
      𝔖.linkSource ν.rate ν.βd (V.extend 1).toConfig I.move I.exponent y ≤ σ) :
    IsLinkBound (V.extend 1).toConfig (𝔖.D'.spacingAt x) (𝔖.D'.toDomSeq.sc x)
      ((1 + ν.βd) / 2) x E ((S.L : ℝ) ^ 2 * (Cfl * σ)) := by
  let V' := (V.extend 1).toConfig
  have hb (y : Site S.size) (hy : d1 x y ≤ S.L ^ 𝔖.D.toDomSeq.sc x) :
      𝔖.IsFormBoundAt ν.βd V' E y y (Cfl * σ) :=
    (hf.isFormBoundAt y (hx y hy)).mono (τ' := Cfl * σ)
      (mul_le_mul_of_nonneg_left ((weightedUnitNorm_add_dataNorm_le_linkSource
        (𝔖 := 𝔖) (δ := ν.rate) (β := ν.βd) (U := V') (A := I.move)
        (E := I.exponent) (x := y) hδ).trans (hs y (hx y hy) ((d1_comm y x).trans_le hy))) hC)
  have hL : 1 ≤ (S.L : ℝ) := Nat.one_le_cast.2 S.L_pos
  have hpow : S.L ^ 𝔖.D'.toDomSeq.sc x ≤ S.L ^ 𝔖.D.toDomSeq.sc x :=
    Nat.pow_le_pow_right S.L_pos (𝔖.sc_le x)
  constructor
  · intro y hy
    have hd : d1 x y ≤ S.L ^ 𝔖.D.toDomSeq.sc x := hy.trans hpow
    have ha : 𝔖.D'.spacingAt x ≤ S.L * 𝔖.D.spacingAt y :=
      (𝔖.spacingAt_le x).trans (𝔖.D.spacingAt_le_mul_spacingAt (x := x) (p := y)
        hp ((dinf_comm y x).trans_le ((dinf_le_d1 x y).trans hd)))
    exact (unitNorm_le_sq_mul (S := S) (U := V') (c := E) (x := y)
      (𝔖.D'.spacingAt_pos x).le (𝔖.D.spacingAt_pos y).le hL ha).trans
      (mul_le_mul_of_nonneg_left (hb y hd).1 (sq_nonneg _))
  · intro y hy p hp'
    have hxx : d1 x x ≤ S.L ^ 𝔖.D.toDomSeq.sc x := by simp [d1_self]
    have hm : 0 ≤ Cfl * σ := (unitNorm_nonneg (S := S) (U := V') (c := E)
      (x := x) (𝔖.D.spacingAt_pos x).le).trans (hb x hxx).1
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (𝔖.spacingAt_le x)
      (𝔖.D'.spacingAt_pos x).le) (gradIncrement_nonneg (S := S) (U := V') (c := E)
        (x := x) (z := y) (γ := p))).trans
      (((hb x hxx).2 y (𝔖.Y_subset_X (hx y (hy.trans hpow))) p hp' hy).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hm (one_le_pow₀ hL))
          (by positivity)))

private theorem outerRadiiCast {D : SeqDom} {n q : ℕ} [NeZero q]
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


private theorem outerRadiiRead [NeZero N] {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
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
  rw [outerRadiiCast (D := D₀.toSeqDom) D₀.size_eq_N0] at h ⊢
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
of the output agrees on the reading bonds with the successive product. The layers of the output end at a
scale `n' ≤ n`, with given bounds `t_i`: the scale of the label, the shells around the old region, and one unit near it. -/
theorem outerRadiiFlow [NeZero N] {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
    (D₀ : DomainSeq S e he R) {n n' : ℕ} {θ b : ℝ} {ρ₁ r : ℕ → ℝ} (hn : n' ≤ n)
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
    ∀ {σ : Site S.size → ℝ} {s₀ : ℝ},
    𝔖.IsFlowSource ν.rate s₀ V I.move I.exponent → Cfl * s₀ ≤ 1 / 512 →
    (∀ x ∈ X, ∀ y ∈ 𝔖.Y, d1 y x ≤ S.L ^ 𝔖.D.toDomSeq.sc x →
      𝔖.linkSource ν.rate ν.βd U I.move I.exponent y ≤ σ x) →
    (∀ x ∈ X, (S.L : ℝ) ^ 2 * (Cfl * σ x) ≤ 1 / 512) →
    (∀ x ∈ X, ∀ i ≤ n', x ∈ layerOf Λ n' X i →
      ∀ m, InLayer D₀.toSeqDom Ω n m (x.cast D₀.size_eq_N0) →
      i ≤ D.toDomSeq.sc x ∧ D.toDomSeq.sc x ≤ m ∧
      holderRadiiTarget S θ b ρ₁ n i m
        (S.spacing i / D.spacingAt x * (327680 * holderDecayCost S β (κ x)) +
          S.spacing i / 𝔖.D'.spacingAt x *
            ((S.L : ℝ) ^ 2 * (Cfl * σ x))) (r i)) →
    HasHolderBound D₀.toSeqDom β Ω' n' Y' r
      (U.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 F) := by
  intro U β hβ hβ₁ hs hB σ s₀ hsource hglobal hσ hsrc hlayer
  rcases hrel with ⟨V₂, H, u, hdecay, hV, hu, heq⟩
  let A := AdF1 (fun y ↦ (u y)⁻¹) H
  let J := movedForm (S.spacing 0) E I.form
  let l := fun x ↦ (S.L : ℝ) ^ 2 * (Cfl * σ x)
  let k := fun x ↦ 327680 * holderDecayCost S β (κ x)
  have hU : IsGField G U := (V.extend 1).isGField_toConfig
  have hXY : X ⊆ 𝔖.Y := fun x hx ↦ hX x hx x (by simp [d1_self])
  have hDX (x : Site S.size) (hx : x ∈ X) : D.toDomSeq.sc x ≤ 𝔖.D.toDomSeq.sc x :=
    (hD x hx).trans (𝔖.sc_le x)
  have hsize (x : Site S.size) (hx : x ∈ X) (y) (hy : d1 x y ≤ S.L ^ D.toDomSeq.sc x) :
      unitNorm U I.form (D.spacingAt x) y ≤ 1 / 2048 := by
    have hd : d1 x y ≤ S.L ^ 𝔖.D.toDomSeq.sc x :=
      hy.trans (Nat.pow_le_pow_right S.L_pos (hDX x hx))
    have ha : D.spacingAt x ≤ S.L * 𝔖.D.spacingAt y :=
      (S.spacing_monotone (hDX x hx)).trans (𝔖.D.spacingAt_le_mul_spacingAt (x := x)
        (p := y) hp ((dinf_comm y x).trans_le ((dinf_le_d1 x y).trans hd)))
    exact (unitNorm_le_sq_mul (S := S) (U := U) (c := I.form) (x := y)
      (D.spacingAt_pos x).le (𝔖.D.spacingAt_pos y).le (Nat.one_le_cast.2 S.L_pos) ha).trans
      ((mul_le_mul_of_nonneg_left (hbase.unitNorm_le y (hX x hx y hd)) (sq_nonneg _)).trans hsmall)
  have hE (x : Site S.size) (hx : x ∈ X) : IsLinkBound U (𝔖.D'.spacingAt x) (𝔖.D'.toDomSeq.sc x) β x E (l x) :=
    hflow.outerFlowBound (x := x) (σ := σ x) hδ hC hp (hX x hx) (hσ x hx)
  have hA (x : Site S.size) (hx : x ∈ X) : IsLinkBound U (D.spacingAt x) (D.toDomSeq.sc x) β x A (k x) := by
    have hsub : D.unitCube x ⊆ 𝔖.X := (hmargin x hx).trans 𝔖.Y_subset_X
    have hj : EqOnBondsIn (D.unitCube x) (expMul (S.spacing 0 : ℂ) E I.config)
        (expMul (S.spacing 0 : ℂ) J U) := by
      intro d hd
      have hy : d.2 ∈ 𝔖.Y := hmargin x hx (mem_bondsIn.1 hd).1
      have he : S.spacing 0 * ‖E d.1 d.2‖ < 1 / 4 :=
        (mul_norm_le_unitNorm (U := U) (c := E) (x := d.2) (S.spacing_pos 0).le d.1).trans_lt
          ((unitNorm_mono_unit (S.spacing_pos 0).le (S.spacing_monotone (Nat.zero_le _))).trans_lt
            (((hflow.isFormBoundAt d.2 hy).1.trans
              (mul_le_mul_of_nonneg_left (hsource.norm_le d.2 hy) hC)).trans_lt
                (hglobal.trans_lt (by norm_num))))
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
        (((hE x hx).1 y (hy.trans (Nat.pow_le_pow_right S.L_pos (hD x hx)))).trans (hsrc x hx))
    have hi : unitNorm U I.form (D.spacingAt x) y ≤ 1 / 2048 := hsize x hx y hy
    exact (unitNorm_movedForm_le (S := S) (a := D.spacingAt x) (A := E) (A' := I.form) hU
      (S.spacing_monotone (Nat.zero_le _)) he (hi.trans (by norm_num))).trans
        (by linarith only [he, hi])
  have hstep (x : Site S.size) (hx : x ∈ X) (i m : ℕ)
      (hi : InLayer D₀.toSeqDom Ω' n' i (x.cast D₀.size_eq_N0))
      (hm' : InLayer D₀.toSeqDom Ω n m (x.cast D₀.size_eq_N0)) :
      i ≤ m ∧ (∀ y, d1 x y ≤ S.L ^ i → unitNorm U I.form (S.spacing i) y ≤ 1 / 2048) ∧
      ∃ k l : ℝ, IsLinkBound U (S.spacing i) i β x A k ∧
        IsLinkBound U (S.spacing i) i β x E l ∧ holderRadiiTarget S θ b ρ₁ n i m (k + l) (r i) := by
    rw [funext hΩ] at hi
    rcases (D₀.inLayer_toTorus_iff (Ω := Λ) (j := n') (i := i) hx).1 hi with ⟨hin,hl⟩
    rcases hlayer x hx i hin hl m hm' with ⟨hiD,hDm,hr⟩
    exact ⟨hiD.trans hDm, fun y hy ↦
      (unitNorm_mono_unit (S.spacing_pos i).le (S.spacing_monotone hiD)).trans
        (hsize x hx y (hy.trans (Nat.pow_le_pow_right S.L_pos hiD))),
      _, _, (hA x hx).smallerUnit hβ.le hiD,
      (hE x hx).smallerUnit hβ.le (hiD.trans (hD x hx)), hr⟩
  refine outerRadiiRead (S := S) (β := β) (n := n') (U := U) (W := W) (F := F) (Ω := Ω') (Y := Y') (X := X) (A := A) (E := E)
    (B := I.form) (r := r) D₀ hY' hW hF ?_ ?_ ?_
  · intro d hd
    rw [heq d hd, expMul, expMul, expMul, expMul, hbase.eq d (bondsIn_mono (hXY.trans 𝔖.Y_subset_X) hd)]
  · intro d hd
    have hx : d.2 ∈ X := (mem_bondsIn.1 hd).1
    obtain ⟨i,hi⟩ : ∃ i, InLayer D₀.toSeqDom Ω' n' i (d.2.cast D₀.size_eq_N0) :=
      (exists_inLayer (S := D₀.toSeqDom) (Ω := Ω') h0' n' _).imp fun _ h ↦ h.1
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
  · refine holderRadiiBound (S := S) (θ := θ) (b := b) (β := β) (U := U) (Ω := Ω) (Ω' := Ω') (Y := Y) (Y' := Y')
      (n := n) (n' := n') (t := r) (A := A) (E := E) (B := I.form) (ρ₁ := ρ₁) D₀ hn hL hθ hθ₁ hb hb₁ hρ hgr
      hU hβ.le hβ₁.le h0 hY hB ?_
    intro x hx
    rw [hY'] at hx
    exact hstep x ((D₀.ef_cast_mem_toTorus_iff (Y := X) (x := x)).1 hx)

end CoreLean.WilsonLoop

end
