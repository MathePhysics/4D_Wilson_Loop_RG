module

public import CoreLean.WilsonLoop.Core.EvalPairGauge

/-!
# The pairs of the constructions as upstream's evaluation pairs

Our sets `𝔈_j(X; ρ)`, `𝔈_j(X; θρ)` of Core `def:evaluation-pairs` (`IsConstructionPair`,
`constructionPairs`, `scaledConstructionPairs`) record the five kinds of the Core and the
`G`-transforms.  Upstream's (`EvalKind`, `EvalPair`, `Core/EvaluationPairs.lean`) have only the
moved pairs (iii) over a class `𝓡` of roots.  This file takes for `𝓡` the data of the pairs of the
constructions of the kinds other than (iii) (`constructionRoots`), and shows that every pair of the
constructions is represented by a datum of upstream's kinds
(`IsConstructionPair.exists_represents`), by induction along the formation:

* a pair of the kinds (i), (ii), (iv), (v), and a `G`-transform of one, is a root;
* a moved pair is represented by upstream's move of a datum which represents its parent
  (`PairData.Represents.move_of_isMoveBy`);
* a `G`-transform of a moved pair is represented by the transform of a datum which represents the
  pair (`PairData.Represents.gauge`, which rests on the invariance of upstream's conditions under
  the `G`-transforms, `PairData.IsExplicit.gauge` and `IsMoveField.gauge_exact`).

So every pair of `𝔈_j(X; ρ)` (of `𝔈_j(X; θρ)`) agrees on `X` with an evaluation pair of upstream's
of the large (strict) size (`IsConstructionPair.exists_evalPair`,
`exists_evalPair_of_mem_constructionPairs`, `exists_evalPair_of_mem_scaledConstructionPairs`).

## Main definitions

* `CoreLean.WilsonLoop.CubeSystem.fineGauge`: a gauge transformation of the sites of `C` with
  values in `G`, on upstream's fine lattice.
* `CoreLean.WilsonLoop.constructionRoots`: the class `𝓡` of upstream's kinds for the pairs of the
  constructions.

## Main statements

* `CoreLean.WilsonLoop.IsConstructionPair.exists_represents`: every pair of the constructions is
  represented by a datum of upstream's kinds over `constructionRoots`.
* `CoreLean.WilsonLoop.exists_evalPair_of_mem_constructionPairs`,
  `CoreLean.WilsonLoop.exists_evalPair_of_mem_scaledConstructionPairs`: the pairs of our sets agree
  with upstream's evaluation pairs.

## Implementation notes

* The class `𝓡` is closed under agreement on the set (the conditions read the data there only) and,
  hence, under the `G`-transforms (`constructionRoots_gauge`).
* Upstream's `StepRadii` fix `ρ_{2,i} = cρ_{0,i}`; ours are free, and the statements assume
  `ρ_{2,i} ≤ cρ_{0,i}`, as the Core's radii satisfy (`lem:factor-field`).  Upstream's congruences in
  the gauge field ask `L ≥ 7` (`Scales.four_mul_pow_add_two_lt_size`).

## References

* Core `def:evaluation-pairs`, `eq:moved-pair`, `lem:step-pairs`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField

variable [NeZero N] {C : CubeSystem} {G : GaugeGroup N}

/-! ### The transforms of the data of the pairs -/

/-- **A gauge transformation of the sites of `C`, on upstream's fine lattice**: `u` with values in
`G`, read on the sites of `SequenceAverages.N0 C.seqDom` along `C.size_eq_N0`, with values in
`GL(N, ℂ)` (`Site.castGauge` at `C.size_eq_N0`). -/
def CubeSystem.fineGauge (C : CubeSystem) (u : Site C.size → G.carrier) :
    Site (SequenceAverages.N0 C.seqDom) → GLN :=
  Site.castGauge C.size_eq_N0 u

omit [NeZero N] in
@[simp]
theorem CubeSystem.fineGauge_cast (C : CubeSystem) (u : Site C.size → G.carrier) (x : Site C.size) :
    C.fineGauge u (x.cast C.size_eq_N0) = u x :=
  Site.castGauge_cast _ u x

omit [NeZero N] in
/-- The gauge transformation on upstream's fine lattice has its values in `G`. -/
theorem CubeSystem.fineGauge_mem (C : CubeSystem) (u : Site C.size → G.carrier)
    (y : Site (SequenceAverages.N0 C.seqDom)) : C.fineGauge u y ∈ G.carrier :=
  Site.castGauge_mem _ u y

omit [NeZero N] in
/-- **The datum of the `G`-transform of a pair is the transform of its datum** on the bonds of `X`
(Core `def:evaluation-pairs`(i)): the transform by `u` of `q` with the gauge field `U^u` agrees with
the transform of the datum of `q` by the transported `u`. -/
theorem PairOn.toPairData_gauge_agree {X : Finset (Site C.size)} (q : PairOn N X)
    (U : SupportField G X) (Ω : ℕ → Finset (Site C.size)) (j : ℕ) (u : Site C.size → G.carrier) :
    ((q.gauge fun x ↦ (u x : GLN)).toPairData Ω j (U.gauge u)).Agree
      ((q.toPairData Ω j U).gauge (C.fineGauge u)) := by
  have hX := C.fineSet_toTorus X
  refine ⟨rfl, rfl, rfl, fun ν y hy ↦ ?_, fun ν y hy ↦ ?_, fun ν y hy ↦ ?_⟩ <;>
    obtain ⟨x, rfl⟩ := Site.cast_surjective C.size_eq_N0 y
  · have hb := (cast_mem_bondsOf_fineSet_iff hX).1 hy
    simp only [toPairData_Ub, PairData.gauge_Ub, Config.cast_apply_cast, Config.gauge,
      ← Site.cast_add_unit, CubeSystem.fineGauge_cast]
    rw [toConfig_of_mem _ hb, toConfig_of_mem _ hb, gauge_U]
  · have hb := (cast_mem_bondsOf_fineSet_iff hX).1 hy.1
    simp only [toPairData_J, PairData.gauge_J, AdF1, Form1.cast_apply_cast,
      CubeSystem.fineGauge_cast]
    rw [toForm_of_mem _ hb, toForm_of_mem _ hb, gauge_J]
  · have hb := (cast_mem_bondsOf_fineSet_iff hX).1 hy
    simp only [toPairData_U, PairData.gauge_U, Config.cast_apply_cast, Config.gauge,
      ← Site.cast_add_unit, CubeSystem.fineGauge_cast, GField.toConfig,
      SupportField.extend_of_mem _ _ hb, SupportField.gauge, Subgroup.coe_mul, Subgroup.coe_inv]

/-! ### The roots -/

/-- **The roots of upstream's kinds for the pairs of the constructions** (Core
`def:evaluation-pairs`, upstream's class `𝓡`): the data which agree on their set with the datum of a
pair of the constructions of a kind other than (iii) — the kinds (i), (ii), (iv), (v) and their
`G`-transforms — with the gauge field of its base. -/
def constructionRoots (P : PairSpaceParams N C G) (D : ℕ → Set (Finset (Site C.size)))
    (R : EvaluationRadii) (𝓚 : ConstructionClasses C G) : Set (PairData C.seqDom N) :=
  {Pd | ∃ o κ Ω j X q U 𝔄, κ ≠ .moved ∧ IsConstructionPair P D R 𝓚 o κ Ω j X q U 𝔄 ∧
    Pd.Agree (q.toPairData Ω j U)}

variable {P : PairSpaceParams N C G} {D : ℕ → Set (Finset (Site C.size))} {R : EvaluationRadii}
  {𝓚 : ConstructionClasses C G} {o : ℕ∞} {κ : ConstructionKind} {Ω : ℕ → Finset (Site C.size)}
  {j : ℕ} {X : Finset (Site C.size)} {q : PairOn N X} {U : SupportField G X} {𝔄 : Form1 N C.size}

/-- **The roots are closed under the `G`-transforms** (Core `def:evaluation-pairs`(i)). -/
theorem constructionRoots_gauge (u : Site C.size → G.carrier) {Pd : PairData C.seqDom N}
    (hPd : Pd ∈ constructionRoots P D R 𝓚) :
    Pd.gauge (C.fineGauge u) ∈ constructionRoots P D R 𝓚 :=
  let ⟨o, κ, Ω, j, X, q, U, _, hκ, h, hag⟩ := hPd
  ⟨o, κ, Ω, j, X, _, _, _, hκ, h.gauge u,
    (hag.gauge _).trans (q.toPairData_gauge_agree U Ω j u).symm⟩

omit [NeZero N] in
/-- The gauge field of the datum of a pair lies in `G`. -/
theorem PairOn.toPairData_U_mem (q : PairOn N X) (U : SupportField G X) (μ : Fin 4)
    (y : Site (SequenceAverages.N0 C.seqDom)) : (q.toPairData Ω j U).U μ y ∈ G.carrier := by
  obtain ⟨x, rfl⟩ := Site.cast_surjective C.size_eq_N0 y
  simp only [toPairData_U, Config.cast_apply_cast]
  exact ((U.extend 1) μ x).2

/-- **The configuration of the datum of a pair with the explicit conditions lies in `G^c`**, for
`G ⊂ G^c` (`𝐔 = e^{ia₀A'}U` on the bonds of `X`, `1` off them). -/
theorem HasExplicitConditions.toPairData_Ub_mem {bd : LayerBounds}
    (hComplex : G.carrier ≤ G.complexified) (h : HasExplicitConditions P Ω bd j q U) (μ : Fin 4)
    (y : Site (SequenceAverages.N0 C.seqDom)) : (q.toPairData Ω j U).Ub μ y ∈ G.complexified := by
  obtain ⟨A', F, hA⟩ := h
  obtain ⟨x, rfl⟩ := Site.cast_surjective C.size_eq_N0 y
  simp only [PairOn.toPairData_Ub, Config.cast_apply_cast]
  exact PairOn.toConfig_mem_complexified_of_eq P.setting.hG hComplex hA.eq hA.form_mem μ x

namespace IsConstructionPair

variable {Cα c : ℝ}

/-- **The datum of a pair of the kinds other than (iii) is a root** and represents itself. -/
theorem represents_toPairData_of_ne_moved (hComplex : G.carrier ≤ G.complexified)
    (h : IsConstructionPair P D R 𝓚 o κ Ω j X q U 𝔄) (hκ : κ ≠ .moved) :
    (q.toPairData Ω j U).Represents P.setting.pair (R.toStepRadii P.β Cα c)
      (constructionRoots P D R 𝓚) (q.toPairData Ω j U) :=
  ⟨.root ⟨o, κ, Ω, j, X, q, U, 𝔄, hκ, h, .refl _⟩, .refl _, q.toPairData_U_mem U,
    h.hasExplicitConditions.toPairData_Ub_mem hComplex⟩

/-- **Every pair of the constructions is represented by a datum of upstream's kinds** (Core
`def:evaluation-pairs`): with the roots `constructionRoots` of the kinds other than (iii), a pair
`q` of `𝔈_j(X; ρ)` with the gauge field `U` of its base is represented (`PairData.Represents`) by a
datum of upstream's kinds `EvalKind`, for `G ⊂ G^c`, `L ≥ 7` and `ρ_{2,i} ≤ cρ_{0,i}`.  The moved
pairs are upstream's moves (`PairData.Represents.move_of_isMoveBy`); the `G`-transforms of the moved
pairs are upstream's transforms (`PairData.Represents.gauge`). -/
theorem exists_represents (hL : 7 ≤ C.L) (hComplex : G.carrier ≤ G.complexified)
    (hρ₂ : ∀ i, R.ρ₂ i ≤ c * R.ρ₀ i) (h : IsConstructionPair P D R 𝓚 o κ Ω j X q U 𝔄) :
    ∃ Pd : PairData C.seqDom N, Pd.Represents P.setting.pair (R.toStepRadii P.β Cα c)
      (constructionRoots P D R 𝓚) (q.toPairData Ω j U) := by
  induction h with
  | trivial hXD hj => exact ⟨_, represents_toPairData_of_ne_moved hComplex (.trivial hXD hj) nofun⟩
  | minimiser hXD hj hr hE =>
    exact ⟨_, represents_toPairData_of_ne_moved hComplex (.minimiser hXD hj hr hE) nofun⟩
  | chain h₀ hs₀ ho hc hXY h =>
    exact ⟨_, represents_toPairData_of_ne_moved hComplex (.chain h₀ hs₀ ho hc hXY h) nofun⟩
  | @step _ _ κ _ _ _ _ _ _ _ _ _ _ _ _ A ψ h' hXX' hs h ih =>
    by_cases hκ : κ = .moved
    · cases hs with
      | freeField | twisted => cases hκ
      | moved hm =>
        obtain ⟨Pd, hPd⟩ := ih
        have hq := h'.hasExplicitConditions.memComplexified hComplex
        exact ⟨_, hPd.move_of_isMoveBy hL h'.le_k h'.hasExplicitConditions (fun b ↦ (hq b).1)
          (fun b ↦ (hq b).2) h.le hXX' h.label hm (hρ₂ _)⟩
    · exact ⟨_, represents_toPairData_of_ne_moved hComplex (.step A ψ h' hXX' hs h) hκ⟩
  | @gauge o κ Ω j X q U 𝔄 h u ih =>
    by_cases hκ : κ = .moved
    · obtain ⟨Pd, hPd⟩ := ih
      exact ⟨_, (hPd.gauge hComplex (C.fineGauge_mem u) fun _ ↦
        constructionRoots_gauge u).trans_agree (q.toPairData_gauge_agree U Ω j u).symm⟩
    · exact ⟨_, represents_toPairData_of_ne_moved hComplex (.gauge h u) hκ⟩

/-- **A pair of the constructions agrees with an evaluation pair of upstream's** (Core
`def:evaluation-pairs`): a pair of `𝔈_j(X; ρ)` with the gauge field `U` of its base agrees on `X`
with a datum of upstream's set `𝔈_j(X; ρ)` (`EvalPair` of the large size) over the roots
`constructionRoots`. -/
theorem exists_evalPair (hL : 7 ≤ C.L) (hComplex : G.carrier ≤ G.complexified)
    (hρ₂ : ∀ i, R.ρ₂ i ≤ c * R.ρ₀ i) (h : IsConstructionPair P D R 𝓚 o κ Ω j X q U 𝔄) :
    ∃ Pd : PairData C.seqDom N, EvalPair P.setting.pair (R.toStepRadii P.β Cα c)
      (constructionRoots P D R 𝓚) .large Pd ∧ Pd.Agree (q.toPairData Ω j U) := by
  obtain ⟨Pd, hPd⟩ := h.exists_represents (Cα := Cα) hL hComplex hρ₂
  have hq := h.hasExplicitConditions.memComplexified hComplex
  exact ⟨Pd, hPd.evalPair ((PairOn.isExplicit_large_toPairData_iff (fun b ↦ (hq b).1)
    fun b ↦ (hq b).2).2 h.hasExplicitConditions) (C.size_eq_N0 ▸ C.four_mul_pow_lt_size h.le_k),
    hPd.agree⟩

end IsConstructionPair

variable {Cα c : ℝ}

/-- **The pairs of `𝔈_j(X; ρ)` agree with upstream's evaluation pairs** (Core
`def:evaluation-pairs`): every pair of `constructionPairs` has a gauge field of its base with which
it agrees on `X` with a datum of upstream's `EvalPair` of the large size over
`constructionRoots`. -/
theorem exists_evalPair_of_mem_constructionPairs (hL : 7 ≤ C.L)
    (hComplex : G.carrier ≤ G.complexified) (hρ₂ : ∀ i, R.ρ₂ i ≤ c * R.ρ₀ i)
    (hq : q ∈ constructionPairs P D R 𝓚 Ω j X) :
    ∃ (U : SupportField G X) (Pd : PairData C.seqDom N), EvalPair P.setting.pair
      (R.toStepRadii P.β Cα c) (constructionRoots P D R 𝓚) .large Pd ∧
        Pd.Agree (q.toPairData Ω j U) :=
  let ⟨_, _, U, _, h⟩ := hq
  ⟨U, h.exists_evalPair hL hComplex hρ₂⟩

/-- **The pairs of `𝔈_j(X; θρ)` agree with upstream's evaluation pairs of the strict size** (Core
`def:evaluation-pairs`): every pair of `scaledConstructionPairs` has a gauge field of its base with
which it agrees on `X` with a datum of upstream's `EvalPair` of the strict size over
`constructionRoots`. -/
theorem exists_evalPair_of_mem_scaledConstructionPairs (hL : 7 ≤ C.L)
    (hComplex : G.carrier ≤ G.complexified) (hρ₂ : ∀ i, R.ρ₂ i ≤ c * R.ρ₀ i)
    (hq : q ∈ scaledConstructionPairs P D R 𝓚 Ω j X) :
    ∃ (U : SupportField G X) (Pd : PairData C.seqDom N), EvalPair P.setting.pair
      (R.toStepRadii P.β Cα c) (constructionRoots P D R 𝓚) .strict Pd ∧
        Pd.Agree (q.toPairData Ω j U) := by
  obtain ⟨_, _, U, _, h, hs, -⟩ := hq
  obtain ⟨Pd, hPd⟩ := h.exists_represents (Cα := Cα) hL hComplex hρ₂
  have hm := h.hasExplicitConditions.memComplexified hComplex
  exact ⟨U, Pd, hPd.evalPair ((PairOn.isExplicit_strict_toPairData_iff (fun b ↦ (hm b).1)
    fun b ↦ (hm b).2).2 hs) (C.size_eq_N0 ▸ C.four_mul_pow_lt_size h.le_k), hPd.agree⟩

end WilsonLoop

end CoreLean
