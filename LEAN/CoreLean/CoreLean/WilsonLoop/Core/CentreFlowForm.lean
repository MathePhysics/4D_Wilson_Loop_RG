module

public import CoreLean.WilsonLoop.Core.HolderRadii

/-!
# The form of the third configuration over the gauge field of the centre

Core, `prop:third-configuration`, `prop:chain-excess`, at a pair with the gauge field `U`, its own current, and vanishing forms: the third configuration is `e^{ia₀𝔥}U` up to a gauge, where `e^{ia₀𝔥}` is the product of the comparison of the minimisers and of the move of the collar flow.

* `DomainSeq.HasOuterDecay.exists_isLinkBound`: the form `𝔥`, its size, and its Hölder bound.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths LatticeKappa RetainedSmallField Lattices SeqDom SequenceAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales}

/-- **The form of the third configuration over `U`** (Core, `prop:chain-excess`, `lem:link-product`, at vanishing fields): if the base of the flow is `U` and the flow field `E` satisfies `eq:link-product` with the numbers `l` in the units of the sequence `D₁`, then `W` is `e^{ia₀𝔥}U` on `X`, and `𝔥`
satisfies at every site of `X` the inequalities of `eq:link-product` with twice the sum of the cost of the comparison and of the number of the flow field in the unit of the site. -/
theorem DomainSeq.HasOuterDecay.exists_isLinkBound {e' R' : ℕ} {he' : e' ≤ S.mT} [NeZero R'] {D : DomainSeq S e' he' R'} {f P : ℕ} {hf : f ≤ S.mT} {D₁ : DomainSeq S f hf P} {U B : Config N S.size} (hU : IsGField G U) {E : Form1 N S.size} {X T Y₀ : Finset (Site S.size)}
    (hbase : EqOnBondsIn Y₀ B U) {β : ℝ} {l : Site S.size → ℝ} (hE : ∀ x ∈ X, IsLinkBound U (D₁.spacingAt x) (D₁.toDomSeq.sc x) β x E (l x)) (hRM : 4 * S.L ≤ R' * S.L ^ e') (hXY : X ⊆ Y₀) (hT : ∀ x ∈ X, D.unitCube x ⊆ T)
    (hD : ∀ x ∈ X, D.toDomSeq.sc x ≤ D₁.toDomSeq.sc x) (hmargin : ∀ x ∈ X, D.unitCube x ⊆ Y₀) {W : Config N S.size} {m₀ : ℝ} {κ : Site S.size → ℝ} (hrel : D.HasOuterDecay G T X (expMul (S.spacing 0 : ℂ) E B) W m₀ κ) (hm : 0 ≤ m₀)
    (hk : ∀ x ∈ X, 0 ≤ κ x) (hβ : 0 < β) (hβ₁ : β < 1) (hs : 8 * holderDecayCost S β m₀ < 1 / 256) (hl : ∀ x ∈ X, l x ≤ 1 / 512)
    (hsum : ∀ x ∈ X, 327680 * holderDecayCost S β (κ x) + D.spacingAt x / D₁.spacingAt x * l x ≤ 1 / 4194304) :
    ∃ 𝔥 : Form1 N S.size, EqOnBondsIn X W (expMul (S.spacing 0 : ℂ) 𝔥 U) ∧
      ∀ x ∈ X, IsLinkBound U (D.spacingAt x) (D.toDomSeq.sc x) β x 𝔥 (2 * (327680 * holderDecayCost S β (κ x) + D.spacingAt x / D₁.spacingAt x * l x)) := by
  obtain ⟨k, hke⟩ : ∃ k : Site S.size → ℝ, k = fun x ↦ 327680 * holderDecayCost S β (κ x) := ⟨_, rfl⟩
  have hsum' (x : Site S.size) (hx : x ∈ X) : k x + D.spacingAt x / D₁.spacingAt x * l x ≤ 1 / 4194304 := by
    rw [hke]
    exact hsum x hx
  obtain ⟨V₂, H, u, hdecay, hV, hu, heq⟩ := hrel
  obtain ⟨A, hA⟩ : ∃ A : Form1 N S.size, A = AdF1 (fun y ↦ (u y)⁻¹) H := ⟨_, rfl⟩
  -- the two factors
  have hAb (x : Site S.size) (hx : x ∈ X) : IsLinkBound U (D.spacingAt x) (D.toDomSeq.sc x) β x A (k x) := by
    rw [hA, hke]
    refine hdecay.isLinkBound_decay (x := x) (d := κ x) (β := β) (A := E) (u := u) hRM hm le_rfl (hk x hx) hβ hβ₁ hs hU (hT x hx)
      (fun b hb ↦ ?_) (fun y hy ↦ hu y (hT x hx hy)) fun y hy ↦ ?_
    · rw [hV b (bondsIn_mono (hT x hx) hb), Config.gauge, Config.gauge, expMul, expMul, hbase b (bondsIn_mono (hmargin x hx) hb)]
    · exact (unitNorm_mono_unit (D.spacingAt_pos x).le (S.spacing_monotone (hD x hx))).trans
        (((hE x hx).1 y (hy.trans (Nat.pow_le_pow_right S.L_pos (hD x hx)))).trans ((hl x hx).trans (by norm_num)))
  have hEb (x : Site S.size) (hx : x ∈ X) : IsLinkBound U (D.spacingAt x) (D.toDomSeq.sc x) β x E (D.spacingAt x / D₁.spacingAt x * l x) :=
    (hE x hx).smallerUnit hβ.le (hD x hx)
  -- their product
  obtain ⟨c, hc⟩ : ∃ c : Bool → Form1 N S.size, c = fun i ↦ if i then A else E := ⟨_, rfl⟩
  obtain ⟨m, hme⟩ : ∃ m : Site S.size → Bool → ℝ, m = fun x i ↦ if i then k x else D.spacingAt x / D₁.spacingAt x * l x := ⟨_, rfl⟩
  have hcb (x : Site S.size) (hx : x ∈ X) : ∀ i ∈ [true, false], IsLinkBound U (D.spacingAt x) (D.toDomSeq.sc x) β x (c i) (m x i) := by
    intro i _
    rw [hc, hme]
    cases i
    · exact hEb x hx
    · exact hAb x hx
  have hms (x : Site S.size) : ([true, false].map (m x)).sum = k x + D.spacingAt x / D₁.spacingAt x * l x := by
    rw [hme]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ite_true, Bool.false_eq_true, ite_false, add_zero]
  have ha (x : Site S.size) : S.spacing 0 ≤ D.spacingAt x := S.spacing_monotone (Nat.zero_le _)
  refine ⟨linkForm (S.spacing 0) c [true, false], fun b hb ↦ ?_, fun x hx ↦ ?_⟩
  · have hx : b.2 ∈ X := (mem_bondsIn.1 hb).1
    have h := expU_linkForm (c := c) (κ := m b.2) (r := [true, false]) hU (ha b.2) (fun i hi ↦ (hcb b.2 hx i hi).1 b.2 (by rw [d1_self]; exact Nat.zero_le _)) ((hms b.2).trans_le (hsum' b.2 hx)) b.1
    have h₁ : expU ((Complex.I * (S.spacing 0 : ℂ)) • linkForm (S.spacing 0) c [true, false] b.1 b.2) = expU ((Complex.I * (S.spacing 0 : ℂ)) • A b.1 b.2) * expU ((Complex.I * (S.spacing 0 : ℂ)) • E b.1 b.2) := by
      rw [h, hc]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, ite_true, Bool.false_eq_true, ite_false, mul_one]
    have h₂ : B b.1 b.2 = U b.1 b.2 := hbase b (bondsIn_mono hXY hb)
    rw [heq b hb, ← hA, expMul, expMul, expMul, h₂, h₁, mul_assoc]
  · have h := isLinkBound_linkForm (c := c) (κ := m x) (r := [true, false]) hU (le_refl (S.spacing (D.toDomSeq.sc x))) hβ₁.le (hcb x hx) ((hms x).trans_le (hsum' x hx))
    rw [hms x, hke] at h
    exact h

end CoreLean.WilsonLoop

end
