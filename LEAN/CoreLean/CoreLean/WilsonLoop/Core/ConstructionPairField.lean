module

public import CoreLean.WilsonLoop.Core.ConstructionPairs
public import CoreLean.WilsonLoop.Core.DeepMembership
public import CoreLean.WilsonLoop.Core.DeepMembershipPairs
public import CoreLean.WilsonLoop.Core.FactorFieldProduct
public import CoreLean.WilsonLoop.Core.PairSpaceGauge

/-!
# The field of the move of a pair of the constructions

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) `lem:factor-field`(ii) for the pairs of
`def:evaluation-pairs`.  The field of the move `𝔄` of a pair of `𝔈_j(X; ρ)` is the logarithm of the
ordered product of the fields of its formation after its last chain.  These fields belong to scales
of at least `j`, each has the size `ρ_{2,g}` at its scale `g`, and at most two belong to any one
scale, "the field of a step or a free field and the field of a twisted pair" (the end of
`def:evaluation-pairs`).  So `eq:factor-field` holds for `𝔄` at every scale `i ≤ j`, and
`a₀‖𝔄‖ ≤ 1/32` on the bonds of `X`.

## Main definitions and statements

* `IsFormationFields`: a list of fields with their scales is that of a formation after its last
  chain, with the count of the fields at a scale, their sizes, and the field of the move.
* `IsConstructionPair.exists_isFormationFields`: **every pair of the constructions has such a
  list**, for all radii.
* `EvaluationRadii.IsValidForFactorField`: the hypotheses of `lem:factor-field`(ii) on the radii;
  `StepNumbers.IsAdmissible.isValidForFactorField` gives them for the admissible radii,
  `EvaluationRadii.IsConstant.isValidForFactorField` for constant ones.
* `IsConstructionPair.exists_isFactorField`, `IsConstructionPair.moveField_bound`:
  **`eq:factor-field` for the field of the move**.
* `IsConstructionPair.isLogMoveField_movedFormOn_of_isValidForFactorField` supplies the logarithm
  for a step over a restricted parent.
* `IsConstructionPair.spacing_zero_mul_norm_moveField_le`: `a₀‖𝔄‖ ≤ 1/32` on the bonds of `X`.

## Implementation notes

* The list is in the order of the matrix product: its head is the field of the last formation.
* A second field at one scale is that of a twisted pair, and a twisted pair is not formed over a
  twisted pair.  So the induction carries that a pair of another kind of a set at the scale `j` has
  at most one field at the scale `j`.
* A family of pairs (`IsConstructionFamily`) has these bounds at every parameter, by
  `IsConstructionFamily.isConstructionPair`.

## References

* Core `def:evaluation-pairs`, `lem:factor-field`, `eq:factor-field`, `def:admissible`.
-/

@[expose] public section

open Finset Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The sizes and the products read the bonds of the set -/

section General

variable {S : Scales} {G : GaugeGroup N} {X : Finset (Site S.size)}

/-- **The field of a product is covariant under the gauge transformations** (Core
`lem:covariance`). -/
theorem AdF1_factorField {m : ℕ} {ι : Type*} (a : ℝ) (u : Site m → GLN) (A : ι → Form1 N m)
    (l : List ι) :
    AdF1 u (factorField a A l) = factorField a (fun e ↦ AdF1 u (A e)) l := by
  induction l with
  | nil => exact AdF1_zero u
  | cons e l ih => rw [factorField_cons, AdF1_movedForm, ih, factorField_cons]

/-- **The conclusions of `lem:factor-field`(ii) read the field on the bonds of `X` only.** -/
theorem IsFactorField.congr {U : Config N S.size} {ι : Type*} {A : ι → Form1 N S.size}
    {l : List ι} {n : ℕ} {R : ℕ → ℝ} {B B' : Form1 N S.size}
    (h : IsFactorField G U X A l n R B) (hB : ∀ b ∈ bondsIn X, B' b.1 b.2 = B b.1 b.2) :
    IsFactorField G U X A l n R B' where
  mem b hb := hB b hb ▸ h.mem b hb
  exp_eq b hb := hB b hb ▸ h.exp_eq b hb
  small b hb := hB b hb ▸ h.small b hb
  bound i hi := by
    have h₁ : RetainedSmallField.supOn (· ∈ bondsIn X) (fun b ↦ ‖B' b.1 b.2‖) =
        RetainedSmallField.supOn (· ∈ bondsIn X) (fun b ↦ ‖B b.1 b.2‖) :=
      congrArg sSup (Set.image_congr fun b hb ↦ congrArg norm (hB b hb))
    have h₂ : RetainedSmallField.supOn
        (fun q : Fin 4 × Fin 4 × Site S.size ↦ plaqCorners q.2.2 q.1 q.2.1 ⊆ X)
          (fun q ↦ ‖Dfw (S.spacing 0 : ℂ) U q.1 (B' q.2.1) q.2.2‖) =
        RetainedSmallField.supOn
          (fun q : Fin 4 × Fin 4 × Site S.size ↦ plaqCorners q.2.2 q.1 q.2.1 ⊆ X)
          (fun q ↦ ‖Dfw (S.spacing 0 : ℂ) U q.1 (B q.2.1) q.2.2‖) := by
      refine congrArg sSup (Set.image_congr fun ⟨μ, ν, x⟩ hx ↦ ?_)
      obtain ⟨hx₀, hxμ, hxν, hxμν⟩ := plaqCorners_subset_iff.1 hx
      simp only [Dfw, hB (ν, x) (mem_bondsIn.2 ⟨hx₀, hxν⟩),
        hB (ν, x + unit _ μ) (mem_bondsIn.2 ⟨hxμ, hxμν⟩)]
    rw [h₁, h₂]
    exact h.bound i hi

end General

/-! ### The fields of a formation -/

variable {C : CubeSystem} {G : GaugeGroup N}

/-- **The fields of a formation after its last chain** (Core `def:evaluation-pairs`, its end, and
the hypotheses of `lem:factor-field`(ii)): `l` lists the fields with their scales in the order of
the product, for a pair of the kind `κ` of a set at the scale `j` on `X` with the gauge field `U` of
its base and the field of the move `𝔄`. -/
structure IsFormationFields (R : EvaluationRadii) (κ : ConstructionKind) (j : ℕ)
    {X : Finset (Site C.size)} (U : SupportField G X) (𝔄 : Form1 N C.size)
    (l : List (ℕ × Form1 N C.size)) : Prop where
  /-- The scales of the fields are at least that of the pair, and at most `k`. -/
  scale_mem : ∀ e ∈ l, e.1 ∈ Set.Icc j C.k
  /-- "At most two belong to any one scale". -/
  count_le_two : ∀ i, (l.map Prod.fst).count i ≤ 2
  /-- Only a twisted pair has two fields at the scale of its set. -/
  count_le_one : κ ≠ .twisted → (l.map Prod.fst).count j ≤ 1
  /-- A free field is the first of the fields: the kinds (i) and (ii) have none. -/
  eq_nil : κ.IsRoot → l = []
  /-- Each field has the size `ρ_{2,g}` at its scale `g`, with the differences at `U`. -/
  size : ∀ e ∈ l, IsFieldOfSize C.toScales (U.extend 1).toConfig X e.1 (R.ρ₂ e.1) e.2
  /-- The fields have their values in `𝔤^c`. -/
  mem_lieC : ∀ e ∈ l, ∀ b ∈ bondsIn X, e.2 b.1 b.2 ∈ G.lieC
  /-- The field of the move is the logarithm of the product, formed in turn. -/
  eq_factorField : ∀ b ∈ bondsIn X, 𝔄 b.1 b.2 = factorField (C.spacing 0) Prod.snd l b.1 b.2

namespace IsFormationFields

variable {R : EvaluationRadii} {κ κ' : ConstructionKind} {i j g : ℕ} {X Y : Finset (Site C.size)}
  {U : SupportField G Y} {A 𝔄 𝔄' : Form1 N C.size} {l : List (ℕ × Form1 N C.size)}

/-- A pair whose field of the move is zero has no fields. -/
theorem nil (R : EvaluationRadii) (κ : ConstructionKind) (j : ℕ) (U : SupportField G Y) :
    IsFormationFields R κ j U (0 : Form1 N C.size) [] := by
  constructor <;> simp

/-- No field belongs to a scale below that of the set. -/
theorem count_eq_zero (h : IsFormationFields R κ j U 𝔄 l) (hij : i < j) :
    (l.map Prod.fst).count i = 0 :=
  List.count_eq_zero_of_not_mem fun hi ↦ by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hi
    exact hij.not_ge (h.scale_mem e he).1

/-- **The field of a new stage.**  Over a pair of the kind `κ'` of a set at the scale `g ≥ i` with
the fields `l`, a field `𝐀` of the scale `i` gives the fields `𝐀, l` on `X ⊆ Y`, if at most one of
`l` belongs to the scale `i`, and none unless the new pair is twisted. -/
theorem cons (h : IsFormationFields R κ' g U 𝔄 l) (hκ : ¬κ.IsRoot) (hXY : X ⊆ Y)
    (hji : j ≤ i) (hig : i ≤ g) (hi : i ≤ C.k) (h₁ : (l.map Prod.fst).count i ≤ 1)
    (h₀ : κ ≠ .twisted → (l.map Prod.fst).count i = 0)
    (hA : ∀ b ∈ bondsIn X, A b.1 b.2 ∈ G.lieC)
    (hs : IsFieldOfSize C.toScales ((SupportField.restrict X (U.extend 1)).extend 1).toConfig X i
      (R.ρ₂ i) A)
    (h𝔄 : IsLogMoveField (C.spacing 0) X A 𝔄 𝔄') :
    IsFormationFields R κ j (SupportField.restrict X (U.extend 1)) 𝔄' ((i, A) :: l) where
  scale_mem := List.forall_mem_cons.2
    ⟨⟨hji, hi⟩, fun e he ↦ ⟨hji.trans (hig.trans (h.scale_mem e he).1), (h.scale_mem e he).2⟩⟩
  count_le_two m := by
    rw [List.map_cons, List.count_cons]
    split_ifs with hm
    · obtain rfl : i = m := by simpa using hm
      omega
    · exact h.count_le_two m
  count_le_one hκ := by
    rw [List.map_cons, List.count_cons]
    split_ifs with hm
    · obtain rfl : i = j := by simpa using hm
      rw [h₀ hκ]
    · have hne : i ≠ j := by simpa using hm
      exact (h.count_eq_zero (by omega)).trans_le zero_le_one
  eq_nil h := absurd h hκ
  size := List.forall_mem_cons.2 ⟨hs, fun e he ↦ ((h.size e he).mono hXY).congr
    (SupportField.eqOnBondsIn_toConfig_extend_restrict X _ 1).symm⟩
  mem_lieC := List.forall_mem_cons.2
    ⟨hA, fun e he b hb ↦ h.mem_lieC e he b (bondsIn_mono hXY hb)⟩
  eq_factorField b hb := by
    rw [h𝔄.eq_movedForm b hb, factorField_cons, movedForm_apply, movedForm_apply,
      h.eq_factorField b (bondsIn_mono hXY hb)]

/-- The transforms of the fields are the fields of the transformed pair. -/
theorem gauge (h : IsFormationFields R κ j U 𝔄 l) (u : Site C.size → G.carrier) :
    IsFormationFields R κ j (U.gauge u) (AdF1 (fun x ↦ (u x : GLN)) 𝔄)
      (l.map fun e ↦ (e.1, AdF1 (fun x ↦ (u x : GLN)) e.2)) := by
  have hl : (l.map fun e ↦ (e.1, AdF1 (fun x ↦ (u x : GLN)) e.2)).map Prod.fst =
      l.map Prod.fst := by simp [Function.comp_def]
  exact
    { scale_mem := List.forall_mem_map.2 h.scale_mem
      count_le_two := hl ▸ h.count_le_two
      count_le_one := hl ▸ h.count_le_one
      eq_nil := fun hκ ↦ by rw [h.eq_nil hκ, List.map_nil]
      size := List.forall_mem_map.2 fun e he ↦ (h.size e he).gauge u
      mem_lieC := List.forall_mem_map.2 fun e he b hb ↦
        GaugeGroup.Ad_mem_lieC_of_mem (u _).2 (h.mem_lieC e he b hb)
      eq_factorField := fun b hb ↦ by
        have := congrFun (congrFun
          (AdF1_factorField (C.spacing 0) (fun x ↦ (u x : GLN)) Prod.snd l) b.1) b.2
        rw [factorField, List.foldr_map]
        exact (congrArg (Ad _) (h.eq_factorField b hb)).trans this }

end IsFormationFields

variable [NeZero N] {P : PairSpaceParams N C G} {D : ℕ → Set (Finset (Site C.size))}
  {R : EvaluationRadii} {𝓚 : ConstructionClasses C G} {o : ℕ∞} {κ : ConstructionKind}
  {Ω : ℕ → Finset (Site C.size)} {j : ℕ} {X : Finset (Site C.size)} {q : PairOn N X}
  {U : SupportField G X} {𝔄 : Form1 N C.size}

/-- **The fields of a pair of the constructions** (Core `def:evaluation-pairs`, its end: "among the
fields of a formation after its last chain at most two belong to any one scale, the field of a step
or a free field and the field of a twisted pair").  The field of the move of a pair of `𝔈_j(X; ρ)`
is the logarithm of the ordered product of fields of scales `≥ j`, of the sizes `ρ_2` at their
scales, at most two at any scale.  Nothing is asked of the radii. -/
theorem IsConstructionPair.exists_isFormationFields
    (h : IsConstructionPair P D R 𝓚 o κ Ω j X q U 𝔄) : ∃ l, IsFormationFields R κ j U 𝔄 l := by
  induction h with
  | trivial | minimiser | chain => exact ⟨[], .nil _ _ _ _⟩
  | gauge _ u ih => exact ih.elim fun _ h ↦ ⟨_, h.gauge u⟩
  | step A ψ hp hXX' hs h ih =>
    obtain ⟨l, hl⟩ := ih
    have hi := hs.le.trans hp.le_k
    cases hs with
    | moved hm =>
      have h0 := hl.count_eq_zero (Nat.lt_succ_self _)
      exact ⟨_, hl.cons (by simp [ConstructionKind.IsRoot]) hXX' h.le (Nat.le_succ _) hi
        (h0.trans_le zero_le_one) (fun _ ↦ h0)
        (fun b _ ↦ hm.A_mem b.1 b.2) hm.size.isFieldOfSize h.field⟩
    | freeField hκ hf =>
      obtain rfl := hl.eq_nil hκ
      exact ⟨_, hl.cons (by simp [ConstructionKind.IsRoot]) hXX' h.le le_rfl hi (Nat.zero_le _)
        (fun _ ↦ rfl) hf.A_mem hf.field_size h.field⟩
    | twisted hκ _ _ hA hs =>
      exact ⟨_, hl.cons (by simp [ConstructionKind.IsRoot]) hXX' h.le le_rfl hi
        (hl.count_le_one hκ) (fun h ↦ absurd rfl h) hA hs h.field⟩

/-! ### The estimate -/

/-- **The hypotheses of `lem:factor-field`(ii) on the radii**, at the scales `i ≤ k`:
`ρ_{0,i} ≤ 1`, `ρ_{0,g} ≤ (1 + β₀)(g - i)^{1/2}ρ_{0,i}` for `i < g`, and `ρ_{2,i} = cρ_{0,i}` with
`c ≤ 2^{-10}`.  That `c > 0` follows, as the radii are positive. -/
structure EvaluationRadii.IsValidForFactorField (R : EvaluationRadii) (β₀ c : ℝ) (k : ℕ) :
    Prop where
  /-- The number of the growth is not negative. -/
  β₀_nonneg : 0 ≤ β₀
  /-- `c ≤ 2^{-10}`. -/
  c_le : c ≤ 1 / 1024
  /-- `ρ_{0,i} ≤ 1`. -/
  ρ₀_le_one : ∀ i ≤ k, R.ρ₀ i ≤ 1
  /-- The growth of the radii between scales. -/
  growth : ∀ i g, i < g → g ≤ k → R.ρ₀ g ≤ (1 + β₀) * Real.sqrt ((g : ℝ) - i) * R.ρ₀ i
  /-- `ρ_{2,i} = cρ_{0,i}`. -/
  ρ₂_eq : ∀ i ≤ k, R.ρ₂ i = c * R.ρ₀ i

namespace EvaluationRadii.IsValidForFactorField

variable {R : EvaluationRadii} {β₀ c : ℝ} {i k : ℕ}

/-- The number `c` is positive. -/
theorem c_pos (h : R.IsValidForFactorField β₀ c k) : 0 < c :=
  pos_of_mul_pos_left (h.ρ₂_eq 0 k.zero_le ▸ R.ρ₂_pos 0) (R.ρ₀_pos 0).le

/-- The radii of the fields are at most `2^{-10}`. -/
theorem ρ₂_le (h : R.IsValidForFactorField β₀ c k) (hi : i ≤ k) : R.ρ₂ i ≤ 1 / 1024 :=
  h.ρ₂_eq i hi ▸ (mul_le_of_le_one_right h.c_pos.le (h.ρ₀_le_one i hi)).trans h.c_le

end EvaluationRadii.IsValidForFactorField

/-- **Constant radii** `ρ_0 ≤ 1`, `ρ_2 = cρ_0` with `c ≤ 2^{-10}` satisfy the hypotheses of
`lem:factor-field`(ii) ("every constant sequence of numbers of at most one"). -/
theorem EvaluationRadii.IsConstant.isValidForFactorField {R : EvaluationRadii} (h : R.IsConstant)
    {β₀ c : ℝ} (hβ : 0 ≤ β₀) (hc : c ≤ 1 / 1024) (hρ₀ : R.ρ₀ 0 ≤ 1)
    (hρ₂ : R.ρ₂ 0 = c * R.ρ₀ 0) (k : ℕ) : R.IsValidForFactorField β₀ c k where
  β₀_nonneg := hβ
  c_le := hc
  ρ₀_le_one i _ := (h i).1.trans_le hρ₀
  growth i g hig _ := by
    have hs : 1 ≤ Real.sqrt ((g : ℝ) - i) := by
      rw [Real.one_le_sqrt, le_sub_iff_add_le']
      exact_mod_cast hig
    rw [(h g).1, (h i).1]
    exact le_mul_of_one_le_left (R.ρ₀_pos 0).le (one_le_mul_of_one_le_of_one_le (by linarith) hs)
  ρ₂_eq i _ := by rw [(h i).2.2, (h i).1, hρ₂]

/-- **The admissible radii** `ρ_{0,i} = α_{0,i}/f`, `ρ_{2,i} = cρ_{0,i}` (Core
`lem:factor-field`(i), `def:admissible`) satisfy the hypotheses of `lem:factor-field`(ii), if
`α_{0,i} ≤ f` and `c ≤ 2^{-10}`. -/
theorem StepNumbers.IsAdmissible.isValidForFactorField {T : ThresholdData} {s : StepNumbers}
    (h : s.IsAdmissible T C) (hγ : T.γ < 1) (hq : 0 ≤ T.q₀) {R : EvaluationRadii} {f c : ℝ}
    (hf : 0 < f) (hc : c ≤ 1 / 1024) (hα : ∀ i ≤ C.k, s.α₀ i ≤ f)
    (hρ₀ : ∀ i ≤ C.k, R.ρ₀ i = s.α₀ i / f) (hρ₂ : ∀ i ≤ C.k, R.ρ₂ i = c * R.ρ₀ i) :
    R.IsValidForFactorField T.β₀ c C.k where
  β₀_nonneg := T.β₀_pos.le
  c_le := hc
  ρ₀_le_one i hi := hρ₀ i hi ▸ (div_le_one hf).2 (hα i hi)
  growth i g hig hg := by
    have hr := h.radius_le hγ T.Cα₀_pos.le hq hig hg
    rw [← h.α₀_eq _ hg, ← h.α₀_eq i (hig.le.trans hg)] at hr
    rw [hρ₀ g hg, hρ₀ i (hig.le.trans hg), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hr hf.le
  ρ₂_eq := hρ₂

namespace IsConstructionPair

variable {β₀ c : ℝ}

/-- **`lem:factor-field`(ii) for the pairs of the constructions**: the field of the move is the
field of the product of the fields of the formation after its last chain, with the bounds of
`eq:factor-field` at every scale `i ≤ j` and the differences at the gauge field of the base. -/
theorem exists_isFactorField (h : IsConstructionPair P D R 𝓚 o κ Ω j X q U 𝔄)
    (hR : R.IsValidForFactorField β₀ c C.k) :
    ∃ l, IsFormationFields R κ j U 𝔄 l ∧
      IsFactorField G (U.extend 1).toConfig X Prod.snd l j
        (fun i ↦ factorFieldConst C.L β₀ * c * (1 / 2) ^ (j - i) * R.ρ₀ i) 𝔄 := by
  obtain ⟨l, hl⟩ := h.exists_isFormationFields
  refine ⟨l, hl, (isFactorField_factorField P.setting.hG (fun b _ ↦ (U.extend 1 b.1 b.2).2)
    hR.β₀_nonneg hR.c_pos.le hR.c_le (g := Prod.fst) (fun e he ↦ (hl.scale_mem e he).1)
    hl.count_le_two (fun e he ↦ ⟨(R.ρ₀_pos _).le, hR.ρ₀_le_one _ (hl.scale_mem e he).2⟩)
    (fun i _ ↦ (R.ρ₀_pos i).le)
    (fun i _ e he hie ↦ hR.growth i e.1 hie (hl.scale_mem e he).2)
    (fun e he ↦ hR.ρ₂_eq e.1 (hl.scale_mem e he).2 ▸ hl.size e he) hl.mem_lieC).congr
    hl.eq_factorField⟩

/-- **The estimate `eq:factor-field` for the field of the move of a pair**: for `i ≤ j`,
`a_i‖𝔄‖_∞ + a_i²‖∇_U𝔄‖_∞ ≤ ĉ c 2^{-(j-i)} ρ_{0,i}` on `X`, with the gauge field `U` of the base. -/
theorem moveField_bound (h : IsConstructionPair P D R 𝓚 o κ Ω j X q U 𝔄)
    (hR : R.IsValidForFactorField β₀ c C.k) {i : ℕ} (hi : i ≤ j) :
    C.spacing i * RetainedSmallField.supOn (· ∈ bondsIn X) (fun b ↦ ‖𝔄 b.1 b.2‖) +
      C.spacing i ^ 2 * RetainedSmallField.supOn
        (fun p : Fin 4 × Fin 4 × Site C.size ↦ plaqCorners p.2.2 p.1 p.2.1 ⊆ X)
        (fun p ↦ ‖Dfw (C.spacing 0 : ℂ) (U.extend 1).toConfig p.1 (𝔄 p.2.1) p.2.2‖) ≤
      factorFieldConst C.L β₀ * c * (1 / 2) ^ (j - i) * R.ρ₀ i :=
  let ⟨_, _, hl⟩ := h.exists_isFactorField hR
  hl.bound i hi

/-- **The field of the move of a pair is small**: `a₀‖𝔄‖ ≤ 1/32` on the bonds of `X`, by
`lem:factor-field`(ii). -/
theorem spacing_zero_mul_norm_moveField_le (h : IsConstructionPair P D R 𝓚 o κ Ω j X q U 𝔄)
    (hR : R.IsValidForFactorField β₀ c C.k) :
    ∀ b ∈ bondsIn X, C.spacing 0 * ‖𝔄 b.1 b.2‖ ≤ 1 / 32 :=
  let ⟨_, _, hl⟩ := h.exists_isFactorField hR
  hl.small

/-- **The logarithm for one more step** (Core `def:evaluation-pairs`(iii)–(v),
`lem:factor-field`(ii)). On each bond of the smaller set `Y`, the new field costs at most
`2⁻¹⁰` in units of `a₀`, and the parent field costs at most `1/32`. Their sum is below
`log 2`, so the canonical logarithm exponentiates to the prescribed product. -/
theorem isLogMoveField_movedFormOn_of_isValidForFactorField
    (h : IsConstructionPair P D R 𝓚 o κ Ω j X q U 𝔄) (hR : R.IsValidForFactorField β₀ c C.k)
    {Y : Finset (Site C.size)} {hYX : Y ⊆ X} {i : ℕ} {A : Form1 N C.size} {ψ : Form0 N C.size}
    {κ' : ConstructionKind} {p : PairOn N Y}
    (hf : (q.restrict hYX).IsStep P R 𝓚 κ i (SupportField.restrict Y (U.extend 1)) A ψ j κ' p) :
    IsLogMoveField (C.spacing 0) Y A 𝔄 (movedFormOn (C.spacing 0) Y A 𝔄) := by
  refine isLogMoveField_movedFormOn (C.spacing_pos 0) fun b hb ↦ ?_
  have hr := hR.ρ₂_le (hf.le.trans h.le_k)
  have hs : C.spacing i * ‖A b.1 b.2‖ ≤ R.ρ₂ i := by
    cases hf with
    | moved hm => exact hm.size.isFieldOfSize.A_le b hb
    | freeField _ hp => exact hp.field_size.A_le b hb
    | twisted _ _ _ _ ht => exact ht.A_le b hb
  have ha := (mul_le_mul_of_nonneg_right (C.toScales.spacing_monotone (Nat.zero_le i))
    (norm_nonneg _)).trans (hs.trans hr)
  exact (add_le_add ha (h.spacing_zero_mul_norm_moveField_le hR b (bondsIn_mono hYX hb))).trans_lt
    (by linarith [Real.log_two_gt_d9])

end IsConstructionPair

end CoreLean.WilsonLoop
