module

public import CoreLean.WilsonLoop.Core.CentredMinimiserPolydisc
public import CoreLean.WilsonLoop.Core.FinerSecondOrder
public import CoreLean.WilsonLoop.Core.HolomorphicRealSlice
public import CoreLean.WilsonLoop.Core.PlaquetteActionOn

/-!
# The actions of two minimisers at complex data from those at real data

In `lem:wilson-tail-complex` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) the brackets of
`lem:wilson-tail` are estimated at a pair.  Each of them is the difference of the actions of two
minimisers in the axial gauge, for two sequences of domains, whose data agree on some of the bonds,
and it is small as this is so.  The difference is a holomorphic function of the data, considered as
independent variables with the common data counted once, so `lem:holomorphic-estimates`(v) bounds it
by the bound for real data, which is that of `lem:wilson-tail`.

## Main definitions and statements

* `CoreLean.WilsonLoop.ComplexData.expMul`: the data `e^{iB}V`.
* `CoreLean.WilsonLoop.bondVariables`: a field on the bonds from independent variables.
* `CoreLean.WilsonLoop.DomainSeq.IsMinimiserPolydisc.differentiableOn`: the action of the minimiser
  is holomorphic in the variables.
* `CoreLean.WilsonLoop.IsRealPairNear`: the real data at which the difference has to be estimated.
* `CoreLean.WilsonLoop.norm_plaquetteActionOn_centredMinimiser_sub_le`: the estimate.  A bound `m`
  for each of the two actions against the action of its centre and a bound `m e^{-4x}` for the
  difference at real data give the bound `5 m e^{-x}` at complex data.

## Implementation notes

The two polydiscs have the radius `ρ`, and the data at which one estimates are moves of those of the
centres by at most `ρ/4`.  The real data at which the bound `m e^{-4x}` is needed are those in the
polydiscs which agree wherever the given data and the data of the centres do (`IsRealPairNear`): the
variables at such a bond are the same.

## References

* Core, `lem:wilson-tail-complex`, `lem:wilson-tail`, `lem:holomorphic-estimates`(v),
  `def:chain-pair`(ii).
-/

@[expose] public section

open Finset Metric
open scoped Matrix.Norms.L2Operator ComplexStarModule

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField SequenceIndex _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {S : Scales}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The data `e^{iB}V`** (Core, `thm:background-field`) for a field `B` of matrices on the bonds
of the lattices `T^{(j)}` and complex data `V`. -/
def ComplexData.expMul (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → Mat) (V : ComplexData N S) :
    ComplexData N S :=
  fun j μ x ↦ expU (Complex.I • B j (μ, x)) * V j μ x

/-- The data `e^{iB}V` have values in `G` if `V` has, for `B` with values in `𝔤`. -/
theorem Data.exists_toComplex_eq_expMul {B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → Mat}
    (hB : ∀ j b, B j b ∈ G.lie) (V : Data G S) :
    ∃ V' : Data G S, V'.toComplex = ComplexData.expMul B V.toComplex :=
  ⟨fun j μ x ↦ ⟨expU (Complex.I • B j (μ, x)), expU_I_smul_mem (hB j (μ, x))⟩ * V j μ x, rfl⟩

/-- **A field on the bonds of the lattices from independent variables** (Core,
`lem:wilson-tail-complex`): the variable at the bond `c` of `T^{(j)}`, `j ≤ k`, is that of the index
`κ(c)`, so that bonds with the same index have the same variable.  The field is `0` for `j > k`. -/
def bondVariables {ι : Type*} {hG : G.LieInput}
    (κ : (Σ i : Fin (S.k + 1), Fin 4 × Site (S.cellNum i)) → ι) (B : ι → G.lieCSubmodule hG)
    (j : ℕ) (b : Fin 4 × Site (S.cellNum j)) : Mat :=
  if hj : j < S.k + 1 then (B (κ ⟨⟨j, hj⟩, b⟩) : Mat) else 0

section Variables

variable {ι : Type*} {hG : G.LieInput}
  {κ : (Σ i : Fin (S.k + 1), Fin 4 × Site (S.cellNum i)) → ι} {B : ι → G.lieCSubmodule hG}

theorem bondVariables_of_le {j : ℕ} (hj : j ≤ S.k) (b : Fin 4 × Site (S.cellNum j)) :
    bondVariables κ B j b = B (κ ⟨⟨j, Nat.lt_succ_of_le hj⟩, b⟩) :=
  dite_eq_left (Nat.lt_succ_of_le hj)

/-- The data with variables of norm at most `ρ` are moves of this size. -/
theorem isMoveOn_expMul_bondVariables [Fintype ι] {ρ : ℝ} (hB : ‖B‖ ≤ ρ) (V : ComplexData N S)
    {i : ℕ} (hi : i ≤ S.k) (T : Finset (Fin 4 × Site (S.cellNum i))) :
    G.IsMoveOn T (V i) ρ (ComplexData.expMul (bondVariables κ B) V i) := by
  intro b _
  refine ⟨bondVariables κ B i b, ?_, ?_, rfl⟩ <;> rw [bondVariables_of_le hi]
  · exact (B _).2
  · exact (norm_le_pi_norm B _).trans hB

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)}
  {a₀v a₁v ρ t a : ℝ} {Z : MinimiserCentre G S}

/-- **The action of the minimiser is holomorphic in the data** (Core, the remark after
`def:chain-pair`, `lem:wilson-tail-complex`), on the polydisc of the variables. -/
theorem DomainSeq.IsMinimiserPolydisc.differentiableOn [Fintype ι]
    (h : D.IsMinimiserPolydisc hr hG W a₀v a₁v Z ρ t a) {Y : Finset (Site S.size)} (hY : Y ⊆ W)
    (ζ : Site S.size × Fin 4 × Fin 4 → ℝ)
    (κ : (Σ i : Fin (S.k + 1), Fin 4 × Site (S.cellNum i)) → ι) :
    DifferentiableOn ℂ (fun B : ι → G.lieCSubmodule hG ↦ plaquetteActionOn Y ζ
      (D.centredMinimiser hG W Z (ComplexData.expMul (bondVariables κ B) Z.data.toComplex)))
      (ball 0 ρ) := by
  refine (analyticOnNhd_plaquetteActionOn Y ζ fun μ x hb B hB ↦ ?_).differentiableOn
  refine (h.defined fun i hi ↦ isMoveOn_expMul_bondVariables (κ := κ) (mem_ball_zero_iff.1 hB).le _
    hi _).analyticAt h.Ω_one_subset (V := fun B ↦ (ComplexData.piecewise
      (fun i hi ↦ S.bondsWithin i hi W) (ComplexData.expMul (bondVariables κ B) Z.data.toComplex)
        Z.data.toComplex).toLayer D) (fun c ↦ ?_) (bondsIn_mono hY hb)
  have hi := c.2.1
  by_cases hc : (c.1.2.2, D.lbondSite c) ∈ S.bondsWithin c.scale hi W
  · have he (B : ι → G.lieCSubmodule hG) : (ComplexData.piecewise
        (fun i hi ↦ S.bondsWithin i hi W) (ComplexData.expMul (bondVariables κ B)
          Z.data.toComplex) Z.data.toComplex).toLayer D c = expU (Complex.I •
            (B (κ ⟨⟨c.scale, Nat.lt_succ_of_le hi⟩, (c.1.2.2, D.lbondSite c)⟩) : Mat)) *
              Z.data.toComplex c.scale c.1.2.2 (D.lbondSite c) :=
      (ComplexData.piecewise_apply_of_mem (B := fun i hi ↦ S.bondsWithin i hi W) (i := c.scale) hi
        (b := (c.1.2.2, D.lbondSite c)) hc).trans
          (congrArg (fun A ↦ expU (Complex.I • A) * _) (bondVariables_of_le hi _))
    simp only [he, Units.val_mul]
    refine (analyticAt_expU ?_ _).fun_mul analyticAt_const
    exact (((G.lieCSubmodule hG).subtypeL.comp (ContinuousLinearMap.proj _)).analyticAt B)
  · have he (B : ι → G.lieCSubmodule hG) : (ComplexData.piecewise
        (fun i hi ↦ S.bondsWithin i hi W) (ComplexData.expMul (bondVariables κ B)
          Z.data.toComplex) Z.data.toComplex).toLayer D c =
            Z.data.toComplex c.scale c.1.2.2 (D.lbondSite c) :=
      ComplexData.piecewise_apply_of_notMem (B := fun i hi ↦ S.bondsWithin i hi W) (i := c.scale) hi
        (b := (c.1.2.2, D.lbondSite c)) hc
    simp only [he]
    exact analyticAt_const

end Variables

/-- **Two real data in the polydiscs of two complex data** (Core, `lem:wilson-tail-complex`): the
real data `V₁'`, `V₂'` are moves of those of the centres `Z₁`, `Z₂` by at most `ρ` on the bonds of
`T₁` and `T₂`, and they agree at every bond of both sets where the data of the centres agree and the
complex data `V₁`, `V₂` do.  Elsewhere they may differ: where the data of the centres or the complex
data differ, the rows of the two problems are independent variables of the holomorphic function
which is estimated, and its real points are all the pairs of real values there. -/
structure IsRealPairNear (T₁ T₂ : ∀ i, i ≤ S.k → Finset (Fin 4 × Site (S.cellNum i)))
    (Z₁ Z₂ : Data G S) (V₁ V₂ : ComplexData N S) (ρ : ℝ) (V₁' V₂' : Data G S) : Prop where
  /-- The first data are in their polydisc. -/
  move_left : ∀ i (hi : i ≤ S.k), G.IsMoveOn (T₁ i hi) (Z₁.toComplex i) ρ (V₁'.toComplex i)
  /-- The second data are in their polydisc. -/
  move_right : ∀ i (hi : i ≤ S.k), G.IsMoveOn (T₂ i hi) (Z₂.toComplex i) ρ (V₂'.toComplex i)
  /-- The two data agree where the complex data and the centres do. -/
  agree : ∀ i (hi : i ≤ S.k), ∀ b ∈ T₁ i hi, b ∈ T₂ i hi → Z₁ i b.1 b.2 = Z₂ i b.1 b.2 →
    V₁ i b.1 b.2 = V₂ i b.1 b.2 → V₁' i b.1 b.2 = V₂' i b.1 b.2

/-- **The minimisers of two problems at complex data** (Core, `lem:wilson-tail-complex`,
`lem:holomorphic-estimates`(v)).  Let `Z₁` and `Z₂` be centres of two minimisers, for sequences of
domains `D₁`, `D₂` and supports `W₁`, `W₂`, with polydiscs of the radius `ρ`
(`DomainSeq.IsMinimiserPolydisc`).  Let `T₁` and `T₂` be sets of bonds which contain those of the
layers in the supports, and let the complex data `V₁`, `V₂` be moves of those of the centres of the
size `ρ/4` on them.  Let `Y ⊆ W₁ ∩ W₂` and let `ζ` be a weight, such that

* the action of the plaquettes in `Y` changes by at most `m` along a smooth move of one of the
  fields of the centres of the size `t`;
* for real data in the polydiscs which agree where the given data and the centres do
  (`IsRealPairNear`) the actions of the minimal configurations in the axial gauge differ by at most
  `m e^{-4x}`.

Then the actions of the two minimisers at `V₁` and `V₂` differ by at most `5 m e^{-x}`. -/
theorem norm_plaquetteActionOn_centredMinimiser_sub_le [NeZero N] [CompactSpace G.carrier] {r : ℝ}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {e₁ e₂ : ℕ} {he₁ : e₁ ≤ S.mT} {he₂ : e₂ ≤ S.mT}
    {R₁ R₂ : ℕ} [NeZero R₁] [NeZero R₂] {D₁ : DomainSeq S e₁ he₁ R₁} {D₂ : DomainSeq S e₂ he₂ R₂}
    {W₁ W₂ Y : Finset (Site S.size)} {a₀v a₁v ρ t a : ℝ} {Z₁ Z₂ : MinimiserCentre G S}
    (h₁ : D₁.IsMinimiserPolydisc hr hG W₁ a₀v a₁v Z₁ ρ t a)
    (h₂ : D₂.IsMinimiserPolydisc hr hG W₂ a₀v a₁v Z₂ ρ t a) (hρ : 0 < ρ)
    {T₁ T₂ : ∀ i, i ≤ S.k → Finset (Fin 4 × Site (S.cellNum i))}
    (hT₁ : ∀ i (hi : i ≤ S.k), D₁.layerBonds i hi ∩ S.bondsWithin i hi W₁ ⊆ T₁ i hi)
    (hT₂ : ∀ i (hi : i ≤ S.k), D₂.layerBonds i hi ∩ S.bondsWithin i hi W₂ ⊆ T₂ i hi)
    {V₁ V₂ : ComplexData N S}
    (hV₁ : ∀ i (hi : i ≤ S.k), G.IsMoveOn (T₁ i hi) (Z₁.data.toComplex i) (ρ / 4) (V₁ i))
    (hV₂ : ∀ i (hi : i ≤ S.k), G.IsMoveOn (T₂ i hi) (Z₂.data.toComplex i) (ρ / 4) (V₂ i))
    (hY₁ : Y ⊆ W₁) (hY₂ : Y ⊆ W₂) {ζ : Site S.size × Fin 4 × Fin 4 → ℝ} {m x : ℝ} (hx : 0 ≤ x)
    (hm₁ : ∀ {H w U}, D₁.IsSmoothLayerMove G W₁ Z₁.field.toConfig (fun _ ↦ t) H w U →
      ‖plaquetteActionOn Y ζ U - plaquetteActionOn Y ζ Z₁.field.toConfig‖ ≤ m)
    (hm₂ : ∀ {H w U}, D₂.IsSmoothLayerMove G W₂ Z₂.field.toConfig (fun _ ↦ t) H w U →
      ‖plaquetteActionOn Y ζ U - plaquetteActionOn Y ζ Z₂.field.toConfig‖ ≤ m)
    (hreal : ∀ V₁' V₂' : Data G S, IsRealPairNear T₁ T₂ Z₁.data Z₂.data V₁ V₂ ρ V₁' V₂' →
      IsRegularData hr D₁ W₁ V₁' a → IsRegularData hr D₂ W₂ V₂' a →
      ∀ U₁ U₂ : GField G S.size,
        restrict W₁ U₁ = axialMinimiser hr D₁ W₁ hG (TransportRule.mean S hr hG) a₀v a₁v V₁' →
        restrict W₂ U₂ = axialMinimiser hr D₂ W₂ hG (TransportRule.mean S hr hG) a₀v a₁v V₂' →
        ‖plaquetteActionOn Y ζ U₁.toConfig - plaquetteActionOn Y ζ U₂.toConfig‖ ≤
          m * Real.exp (-(4 * x))) :
    ‖plaquetteActionOn Y ζ (D₁.centredMinimiser hG W₁ Z₁ V₁) -
        plaquetteActionOn Y ζ (D₂.centredMinimiser hG W₂ Z₂ V₂)‖ ≤ 5 * m * Real.exp (-x) := by
  classical
  let I := Σ i : Fin (S.k + 1), Fin 4 × Site (S.cellNum i)
  have hm : 0 ≤ m := by
    obtain ⟨H, w, h⟩ := h₁.move (V := Z₁.data.toComplex) fun i hi b _ ↦
      ⟨0, (G.lieCSubmodule hG).zero_mem, by simpa using hρ.le, by simp⟩
    exact (norm_nonneg _).trans (hm₁ h)
  -- a bond where the data agree has one variable
  let agree (c : I) : Prop := c.2 ∈ T₁ c.1 (Nat.le_of_lt_succ c.1.2) ∧
    c.2 ∈ T₂ c.1 (Nat.le_of_lt_succ c.1.2) ∧
    Z₁.data c.1 c.2.1 c.2.2 = Z₂.data c.1 c.2.1 c.2.2 ∧ V₁ c.1 c.2.1 c.2.2 = V₂ c.1 c.2.1 c.2.2
  let κ (c : I) : I ⊕ I := if agree c then .inl c else .inr c
  let g (B : I ⊕ I → G.lieCSubmodule hG) : ℂ :=
    plaquetteActionOn Y ζ (D₁.centredMinimiser hG W₁ Z₁
      (ComplexData.expMul (bondVariables .inl B) Z₁.data.toComplex)) -
    plaquetteActionOn Y ζ (D₂.centredMinimiser hG W₂ Z₂
      (ComplexData.expMul (bondVariables κ B) Z₂.data.toComplex))
  -- the real points
  have key {B : I ⊕ I → G.lieCSubmodule hG} (hB : ‖B‖ ≤ ρ) (hBr : ∀ b, (B b).val ∈ G.lie) :
      ‖g B‖ ≤ m * Real.exp (-(4 * x)) := by
    have hlie (κ : I → I ⊕ I) (j b) : bondVariables κ B j b ∈ G.lie := by
      unfold bondVariables
      split_ifs
      · exact hBr _
      · exact (lieSubmodule hG).zero_mem
    obtain ⟨V₁', hV₁'⟩ := Data.exists_toComplex_eq_expMul (hlie .inl) Z₁.data
    obtain ⟨V₂', hV₂'⟩ := Data.exists_toComplex_eq_expMul (hlie κ) Z₂.data
    have hmv₁ (i) (hi : i ≤ S.k) (T) : G.IsMoveOn T (Z₁.data.toComplex i) ρ (V₁'.toComplex i) :=
      hV₁' ▸ isMoveOn_expMul_bondVariables hB _ hi _
    have hmv₂ (i) (hi : i ≤ S.k) (T) : G.IsMoveOn T (Z₂.data.toComplex i) ρ (V₂'.toComplex i) :=
      hV₂' ▸ isMoveOn_expMul_bondVariables hB _ hi _
    have h := hreal V₁' V₂' ⟨fun i hi ↦ hmv₁ i hi _, fun i hi ↦ hmv₂ i hi _,
      fun i hi b hb₁ hb₂ hZ hV ↦ Subtype.ext ?_⟩ (h₁.regular fun i hi ↦ hmv₁ i hi _)
      (h₂.regular fun i hi ↦ hmv₂ i hi _) _ _ (restrict_extend 1 _) (restrict_extend 1 _)
    · refine le_of_eq_of_le (congrArg norm (congrArg₂ (fun z w : ℂ ↦ z - w) ?_ ?_)) h
      all_goals refine plaquetteActionOn_eq_of_eqOnBondsIn_gauge (u := 1) ?_
      all_goals rw [Config.gauge_one]
      · rw [← hV₁']
        exact fun b hb ↦ (h₁.real (fun i hi ↦ hmv₁ i hi _) (bondsIn_mono hY₁ hb)).trans
          (congrArg Subtype.val (extend_of_mem 1 _ (bondsIn_mono hY₁ hb))).symm
      · rw [← hV₂']
        exact fun b hb ↦ (h₂.real (fun i hi ↦ hmv₂ i hi _) (bondsIn_mono hY₂ hb)).trans
          (congrArg Subtype.val (extend_of_mem 1 _ (bondsIn_mono hY₂ hb))).symm
    · have hκ : κ ⟨⟨i, Nat.lt_succ_of_le hi⟩, b⟩ = .inl ⟨⟨i, Nat.lt_succ_of_le hi⟩, b⟩ :=
        ite_eq_left ⟨hb₁, hb₂, hZ, hV⟩
      have e₁ := congrFun₂ (congrFun hV₁' i) b.1 b.2
      have e₂ := congrFun₂ (congrFun hV₂' i) b.1 b.2
      rw [Data.toComplex_apply] at e₁ e₂
      rw [e₁, e₂, ComplexData.expMul, ComplexData.expMul, bondVariables_of_le hi,
        bondVariables_of_le hi, hκ, Data.toComplex_apply, Data.toComplex_apply, hZ]
  -- the crude bound
  have hexp : Real.exp (-(4 * x)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  let g₀ := plaquetteActionOn Y ζ Z₁.field.toConfig - plaquetteActionOn Y ζ Z₂.field.toConfig
  have near {B : I ⊕ I → G.lieCSubmodule hG} (hB : ‖B‖ ≤ ρ) : ‖g B - g₀‖ ≤ 2 * m := by
    obtain ⟨H, w, h⟩ := h₁.move fun i hi ↦
      isMoveOn_expMul_bondVariables (κ := .inl) hB Z₁.data.toComplex hi _
    obtain ⟨H', w', h'⟩ := h₂.move fun i hi ↦
      isMoveOn_expMul_bondVariables (κ := κ) hB Z₂.data.toComplex hi _
    rw [sub_sub_sub_comm]
    linarith [norm_sub_le (plaquetteActionOn Y ζ (D₁.centredMinimiser hG W₁ Z₁
      (ComplexData.expMul (bondVariables .inl B) Z₁.data.toComplex)) -
        plaquetteActionOn Y ζ Z₁.field.toConfig) (plaquetteActionOn Y ζ (D₂.centredMinimiser hG W₂
          Z₂ (ComplexData.expMul (bondVariables κ B) Z₂.data.toComplex)) -
            plaquetteActionOn Y ζ Z₂.field.toConfig), hm₁ h, hm₂ h']
  have crude {B : I ⊕ I → G.lieCSubmodule hG} (hB : ‖B‖ ≤ ρ) : ‖g B‖ ≤ 5 * m := by
    have h0 := near (B := 0) (by simpa using hρ.le)
    have h0' := key (B := 0) (by simpa using hρ.le) fun _ ↦ (lieSubmodule hG).zero_mem
    have h := norm_sub_norm_le (g B) (g 0)
    have h' := norm_sub_le_norm_sub_add_norm_sub (g B) g₀ (g 0)
    rw [norm_sub_rev g₀] at h'
    linarith [near hB, mul_le_mul_of_nonneg_left hexp hm]
  -- the variables of the given data
  choose B₁ hB₁ hn₁ hv₁ using hV₁
  choose B₂ hB₂ hn₂ hv₂ using hV₂
  let 𝔠 : I ⊕ I → G.lieCSubmodule hG := Sum.elim
    (fun c ↦ if h : c.2 ∈ T₁ c.1 (Nat.le_of_lt_succ c.1.2) then ⟨B₁ c.1 _ c.2 h, hB₁ _ _ _ h⟩
      else 0)
    fun c ↦ if h : c.2 ∈ T₂ c.1 (Nat.le_of_lt_succ c.1.2) then ⟨B₂ c.1 _ c.2 h, hB₂ _ _ _ h⟩
      else 0
  have hn : ‖𝔠‖ ≤ ρ / 4 := by
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 (Sum.rec (fun c ↦ ?_) fun c ↦ ?_)
    all_goals
      simp only [𝔠, Sum.elim_inl, Sum.elim_inr]
      split_ifs with h
    · exact hn₁ _ _ _ h
    · simpa using by linarith
    · exact hn₂ _ _ _ h
    · simpa using by linarith
  have hg : g 𝔠 = plaquetteActionOn Y ζ (D₁.centredMinimiser hG W₁ Z₁ V₁) -
      plaquetteActionOn Y ζ (D₂.centredMinimiser hG W₂ Z₂ V₂) := by
    refine congrArg₂ (fun U U' ↦ plaquetteActionOn Y ζ U - plaquetteActionOn Y ζ U')
      (DomainSeq.centredMinimiser_congr fun i hi b hb hbW ↦ ?_)
      (DomainSeq.centredMinimiser_congr fun i hi b hb hbW ↦ ?_)
    · have h := hT₁ i hi (mem_inter.2 ⟨hb, hbW⟩)
      rw [ComplexData.expMul, bondVariables_of_le hi, hv₁ i hi b h]
      simp only [𝔠, Sum.elim_inl, dite_eq_left h]
    · have h := hT₂ i hi (mem_inter.2 ⟨hb, hbW⟩)
      rw [ComplexData.expMul, bondVariables_of_le hi]
      by_cases hag : agree ⟨⟨i, Nat.lt_succ_of_le hi⟩, b⟩
      · obtain ⟨h', -, hZ, hV⟩ := id hag
        simp only [κ, ite_eq_left hag, 𝔠, Sum.elim_inl]
        rw [← hV, hv₁ i hi b h', dite_eq_left h']
        exact congrArg _ (congrArg Subtype.val hZ).symm
      · simp only [κ, ite_eq_right hag, 𝔠, Sum.elim_inr, dite_eq_left h]
        exact (hv₂ i hi b h).symm
  rw [← hg]
  have hle (B) (hB : B ∈ ball (0 : I ⊕ I → G.lieCSubmodule hG) ρ) := (mem_ball_zero_iff.1 hB).le
  refine (norm_le_of_real_bonds hρ ((h₁.differentiableOn hY₁ ζ _).sub (h₂.differentiableOn hY₂ ζ _))
    (fun B hB ↦ crude (hle B hB)) (fun B hB ↦ key (hle B hB)) (𝔠 := 𝔠) ?_ ?_).trans ?_
  · exact ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c ↦
      (realPart.norm_le (𝔠 c).val).trans (norm_le_pi_norm 𝔠 c)).trans hn
  · exact ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c ↦
      (imaginaryPart.norm_le (𝔠 c).val).trans (norm_le_pi_norm 𝔠 c)).trans hn
  have h5 : 0 ≤ 5 * m := by linarith
  calc (5 * m) ^ (3 / 4 : ℝ) * (m * Real.exp (-(4 * x))) ^ (1 / 4 : ℝ)
      ≤ (5 * m) ^ (3 / 4 : ℝ) * (5 * m * Real.exp (-(4 * x))) ^ (1 / 4 : ℝ) := by
        gcongr
        linarith
    _ = (5 * m) ^ (3 / 4 : ℝ) * (5 * m) ^ (1 / 4 : ℝ) * Real.exp (-x) := by
        rw [Real.mul_rpow h5 (Real.exp_pos _).le, ← Real.exp_mul, mul_assoc,
          show -(4 * x) * (1 / 4) = -x by ring]
    _ = 5 * m * Real.exp (-x) := by
        rw [← Real.rpow_add_of_nonneg h5 (by norm_num) (by norm_num)]
        norm_num

end CoreLean.WilsonLoop
