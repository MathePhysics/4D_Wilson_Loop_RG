module

public import CoreLean.WilsonLoop.Core.FaceSpread
public import CoreLean.WilsonLoop.Core.SequenceBondAverageOne
public import CoreLean.WilsonLoop.Core.SequenceLayerSlopes
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.PiUnitriangular

/-!
# The average `Q(1)` of a sequence is onto

For a sequence of domains `𝕋 = Ω_0 ⊇ Ω_1 ⊇ ⋯ ⊇ Ω_k ⊇ Ω_{k+1} = ∅` (Core `def:sequence`), the
average `Q(1)` at the trivial configuration maps the `1`-forms of the fine lattice onto the
functions on the positive bonds of the layers `Γ_j` (Core `def:operators`(i), `eq:layers`), for a
logarithm with `log 1 = 0`, and the `𝔤`-valued forms onto the `𝔤`-valued functions.  The bonds of
a layer `Γ_j` lie in `T^{(j)}`, and `(QA)(c)` is the composite average `Q_j(1)A` at `c`
(`eq:composite-linear-part`).

Core `prop:constraint-chart`(iii) proves that `Q` maps the `𝔤`-valued forms onto the `𝔤`-valued
functions for the fields with small plaquettes, under `RM ≥ 4L`, by the test fields of
`lem:function-field` and `cor:test-field` (upstream's
`RetainedVariational.retained_Qseq_surjective_torus`).  Here is the case `U = 1`, for every
sequence of domains (without `RM ≥ 4L`) and for matrix-valued forms, by another route.

The straight paths of adjacent bonds of `T^{(j)}` in one direction share fine bonds, so no
blockwise right inverse of `Q(1)` is at hand.  The proof (ours) uses the composite face spread
`spreadComp j` of `FaceSpread.lean`, a right inverse of `Q_j(1)` (`Qcomp_one_spreadComp`).  Let
`E_c X` be the composite spread of the form `X` at the bond `c` of `T^{(j)}`.  Then
`(Q E_c X)(b)` is

* `X` at `b = c`, and `0` at the other bonds `b` of the layer `Γ_j`: `Q_j E_c X` is `X` at `c`;
* `0` at the bonds `b` of the layers `Γ_i`, `i < j`: the spread of `c` lies on the bonds of
  `T^{(i)}` with an end in `Ω_{i+1}` (`CarriedByBondsMeeting`,
  `carriedByBondsMeeting_Qcomp_one_spreadComp`), since `c` has an end in `Ω_j` and
  `Ω_j ⊆ Ω_{i+1}` is a union of blocks; a bond of `Γ_i` has both ends outside `Ω_{i+1}`.

So `Q ∘ Σ_c E_c` is the identity plus a map that raises the scale of the layers, which is
nilpotent (`LinearMap.surjective_of_unitriangular`), and `Q(1)` is onto for every sequence of
domains, with any number of layers.  `Q(1)` commutes with the real projection onto `𝔤`
(`Qseq_one_map`), which gives the `𝔤`-valued statement.

## Main definitions

* `CoreLean.SequenceAverages.CarriedByBondsMeeting`: a `1`-form of `T^{(j)}` vanishes at the
  bonds with no end in a set `W` of the torus.
* `CoreLean.SequenceAverages.layerLift`: the spread `E_c` of a value at a bond `c` of the layers.

## Main statements

* `CoreLean.MultiscaleAverages.Qcomp_one_spreadComp`: `Q_j(1) ∘ spreadComp j = 1`.
* `CoreLean.SequenceAverages.carriedByBondsMeeting_Qcomp_one_spreadComp`: the spread of a form at
  the bonds of `T^{(j)}` with an end in `Ω_j`, read on `T^{(i)}`, `i < j`, lies on the bonds with
  an end in `Ω_{i+1}`.
* `CoreLean.SequenceAverages.Qseq_apply_of_Qcomp_eq_bondSingle`: the average of a form, at any
  configuration, from its averages on the levels up to that of a bond.
* `CoreLean.SequenceAverages.Qseq_one_layerLift`: `(Q(1) E_c X)(b) = δ_{bc}X` for `j(b) ≤ j(c)`.
* `CoreLean.SequenceAverages.surjective_Qseq_one`: **`Q(1)` is onto.**
* `CoreLean.SequenceAverages.exists_Qseq_one_eq_of_forall_mem_lie`: **`Q(1)` maps the `𝔤`-valued
  forms onto the `𝔤`-valued functions.**

## References

* Core `def:sequence`, `eq:layers`, `def:operators`(i), `eq:composite-linear-part`,
  `prop:relative-average`(v), `prop:constraint-chart`(iii) (the ontoness at the fields with small
  plaquettes); the ontoness is used for the invertibility of `QG(1)Q^*` in
  `thm:landau-operators`(iv) and Supplement `S-prop:current-terms`(c).
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Lattices SeqDom SequenceIndex LatticePaths BlockPaths AxialReference RetainedGauge
  RetainedInteriorStraddling

namespace MultiscaleAverages

variable {h m k j : ℕ}

variable {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

/-- **The composite face spread is a right inverse of the composite average at the trivial
configuration** (Core `eq:composite-linear-part`, `prop:relative-average`(v)): for a logarithm
with `log 1 = 0` and `j ≤ k`, `Q_j(1)(spreadComp j C) = C`, by `Q(1) ∘ spreadStep = 1` at each
step (`Qstep_one_spreadStep`). -/
theorem Qcomp_one_spreadComp (hlog : log 1 = 0) :
    ∀ j ≤ k, ∀ C : Form1 N (nn h m k j), Qcomp h m k inN log 1 j (spreadComp h m k j C) = C
  | 0, _, _ => rfl
  | j + 1, hj, C => by
    rw [Qcomp_succ, LinearMap.comp_apply, spreadComp_succ, LinearMap.comp_apply,
      Qcomp_one_spreadComp hlog j (by omega), Mpow_one hlog, Qstep_one_spreadStep (by omega)]

end MultiscaleAverages

namespace SequenceAverages

open MultiscaleAverages

variable (S : SeqDom)

/-- **A `1`-form of `T^{(j)}` carried by the bonds with an end in `W`**: `F_μ(x) ≠ 0` only if
the point `x` or `x + e_μ` of the torus lies in `W`.  For `W = Ω_{j+1}`, such a form vanishes on
the bonds of the layer `Γ_j` (Core `eq:layers`). -/
def CarriedByBondsMeeting (j : ℕ) (W : Set (Tor (ellT S.L S.mT)))
    (F : Form1 N (nn (hS S) S.mT S.k j)) : Prop :=
  ∀ μ x, F μ x ≠ 0 → levelPoint S j x ∈ W ∨ levelPoint S j (x + unit _ μ) ∈ W

variable {S}

/-- A form carried by the bonds with an end in `W` is carried by those with an end in `W' ⊇ W`. -/
theorem CarriedByBondsMeeting.mono {j : ℕ} {W W' : Set (Tor (ellT S.L S.mT))}
    {F : Form1 N (nn (hS S) S.mT S.k j)} (hF : CarriedByBondsMeeting S j W F) (hW : W ⊆ W') :
    CarriedByBondsMeeting S j W' F :=
  fun μ x hx ↦ (hF μ x hx).imp (@hW _) (@hW _)

/-- A multiple of a form carried by the bonds with an end in `W` is carried by them. -/
theorem CarriedByBondsMeeting.smul {j : ℕ} {W : Set (Tor (ellT S.L S.mT))}
    {F : Form1 N (nn (hS S) S.mT S.k j)} (hF : CarriedByBondsMeeting S j W F) (a : ℂ) :
    CarriedByBondsMeeting S j W (a • F) :=
  fun μ x hx ↦ hF μ x (right_ne_zero_of_smul (show a • F μ x ≠ 0 from hx))

/-- **The face spread of a form carried by the bonds with an end in `Ω_{j+1}` is carried by the
bonds of `T^{(j)}` with an end in `Ω_{j+1}`**, for `j < k`: the bond of a face site `x` of the
block `B(Ly)` joins it to `B(L(y + e_μ))` (`faceSite_add_unit`), and a block lies in `Ω_{j+1}` or
outside it, as its centre does (`RetainedGauge.levelPoint_ofs_up_mem_Ω_succ_iff`). -/
theorem CarriedByBondsMeeting.faceSpread {j : ℕ} (hj : j < S.k)
    {F : Form1 N (nn (hS S) S.mT S.k (j + 1))}
    (hF : CarriedByBondsMeeting S (j + 1) (S.Ω (j + 1)) F) :
    CarriedByBondsMeeting S j (S.Ω (j + 1)) (faceSpread (hS S) S.mT S.k j F) := by
  intro μ x hx
  obtain ⟨y, p, rfl, hy⟩ := exists_faceSite_of_faceSpread_ne_zero hx
  have hd (a : ℤ) (ha : -(hS S : ℤ) ≤ a ∧ a ≤ hS S) :
      InM (hS S) (Function.update (offP (hS S) p) μ a) := fun σ ↦ by
    by_cases hσ : σ = μ
    · subst hσ
      simpa only [Function.update_self] using ha
    · simpa only [Function.update_of_ne hσ] using offP_inM _ p σ
  rw [faceSite_add_unit hj, faceSite,
    levelPoint_ofs_up_mem_Ω_succ_iff S hj _ (hd _ ⟨by omega, le_rfl⟩),
    levelPoint_ofs_up_mem_Ω_succ_iff S hj _ (hd _ ⟨le_rfl, by omega⟩)]
  exact hF μ y hy

/-- **The spread step of a form carried by the bonds with an end in `Ω_{j+1}` is carried by the
bonds of `T^{(j)}` with an end in `Ω_{j+1}`**, for `j < k` (`CarriedByBondsMeeting.faceSpread`). -/
theorem CarriedByBondsMeeting.spreadStep {j : ℕ} (hj : j < S.k)
    {F : Form1 N (nn (hS S) S.mT S.k (j + 1))}
    (hF : CarriedByBondsMeeting S (j + 1) (S.Ω (j + 1)) F) :
    CarriedByBondsMeeting S j (S.Ω (j + 1)) (spreadStep (hS S) S.mT S.k j F) :=
  (hF.faceSpread hj).smul _

variable {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

/-- **The spread of a form at the bonds with an end in `Ω_j`, read on a finer level, lies on the
bonds with an end in the next domain**: for a logarithm with `log 1 = 0`, `j ≤ k`, a form `C` of
`T^{(j)}` carried by the bonds with an end in `Ω_j`, and `i < j`, the form
`Q_i(1)(spreadComp j C)` of `T^{(i)}` is carried by the bonds with an end in `Ω_{i+1}`.  By
induction on `j`: `spreadComp (j + 1) C = spreadComp j C'` with `C' = spreadStep C`, carried by
the bonds with an end in `Ω_{j+1} ⊆ Ω_j` (`CarriedByBondsMeeting.spreadStep`), and `Q_j(1)`
inverts `spreadComp j` (`Qcomp_one_spreadComp`). -/
theorem carriedByBondsMeeting_Qcomp_one_spreadComp (hlog : log 1 = 0) :
    ∀ j ≤ S.k, ∀ C : Form1 N (nn (hS S) S.mT S.k j), CarriedByBondsMeeting S j (S.Ω j) C →
      ∀ i < j, CarriedByBondsMeeting S i (S.Ω (i + 1))
        (Qcomp (hS S) S.mT S.k inN log 1 i (spreadComp (hS S) S.mT S.k j C))
  | 0, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | j + 1, hj, C, hC, i, hi => by
    have hC' := hC.spreadStep (by omega)
    rw [spreadComp_succ, LinearMap.comp_apply]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact carriedByBondsMeeting_Qcomp_one_spreadComp hlog j (by omega) _
        (hC'.mono (S.Ω_succ j)) i hi
    · rwa [Qcomp_one_spreadComp hlog i (by omega)]

variable (S) in
/-- The `1`-form of `T^{(j)}` with the value `X` at a positive bond `c` of the layer `Γ_j` and `0`
elsewhere, `j` the scale of `c`. -/
def bondSingle (c : LBond S) : Mat →ₗ[ℂ] Form1 N (nn (hS S) S.mT S.k c.1.1) :=
  LinearMap.single ℂ (fun _ ↦ Site (nn (hS S) S.mT S.k c.1.1) → Mat) c.1.2.2 ∘ₗ
    LinearMap.single ℂ (fun _ ↦ Mat) (crd S c.1.1 c.1.2.1)

/-- `bondSingle S c X` is `X` at the bond `c` and `0` elsewhere. -/
theorem bondSingle_apply (c : LBond S) (X : Mat) (μ : Fin 4)
    (x : Site (nn (hS S) S.mT S.k c.1.1)) :
    bondSingle S c X μ x =
      (Pi.single c.1.2.2 (Pi.single (crd S c.1.1 c.1.2.1) X : Site _ → Mat) : Form1 N _) μ x :=
  rfl

/-- **The form at a bond of the layer `Γ_j` is carried by the bonds with an end in `Ω_j`**: a bond
of `Γ_j` has an end in `Ω_j` (Core `eq:layers`). -/
theorem carriedByBondsMeeting_bondSingle (c : LBond S) (X : Mat) :
    CarriedByBondsMeeting S c.1.1 (S.Ω c.1.1) (bondSingle S c X) := by
  intro ν x hx
  rw [bondSingle_apply] at hx
  obtain rfl : ν = c.1.2.2 := by
    by_contra hν
    exact hx (by rw [Pi.single_eq_of_ne hν, Pi.zero_apply])
  obtain rfl : x = crd S c.1.1 c.1.2.1 := by
    by_contra hx'
    exact hx (by rw [Pi.single_eq_same, Pi.single_eq_of_ne hx'])
  rw [levelPoint_step S c.2.1, levelPoint_crd S c.2.1 c.2.2.1]
  exact c.2.2.2.1

variable (S) in
/-- **The spread of a value at a bond of the layers**: the composite face spread `E_c X` of the
form of `T^{(j)}` with the value `X` at the bond `c` of the layer `Γ_j` (`bondSingle`). -/
def layerLift (c : LBond S) : Mat →ₗ[ℂ] Form1 N (N0 S) :=
  spreadComp (hS S) S.mT S.k c.1.1 ∘ₗ bondSingle S c

/-- **The average of a form whose average on the level of a bond `c` is a value at `c`** (Core
`def:operators`(i), `eq:layers`), at any configuration `U`: if `Q_{j(c)}(U)A` is the form with the
value `X` at `c`, and `Q_i(U)A`, `i < j(c)`, is carried by the bonds with an end in `Ω_{i+1}`, then
`QA` is `X` at `c` and `0` at the other bonds of the layers of scales at most that of `c`.  The
points of `T^{(j)}` have distinct coordinates, and the bonds of `Γ_i` have no end in `Ω_{i+1}`. -/
theorem Qseq_apply_of_Qcomp_eq_bondSingle [DecidableEq (LBond S)] {U : Config N (N0 S)}
    {A : Form1 N (N0 S)} {b c : LBond S} {X : Mat}
    (hA : Qcomp (hS S) S.mT S.k inN log U c.1.1 A = bondSingle S c X)
    (hA' : ∀ i < c.1.1, CarriedByBondsMeeting S i (S.Ω (i + 1))
      (Qcomp (hS S) S.mT S.k inN log U i A))
    (hbc : b.scale ≤ c.scale) :
    Qseq S inN log U A b = (Pi.single c X : LBond S → Mat) b := by
  rw [Qseq_apply]
  rcases hbc.lt_or_eq with hlt | heq
  · rw [Pi.single_eq_of_ne (fun e ↦ hlt.ne (by rw [e]))]
    by_contra hne
    have hlt' : b.1.1 < c.1.1 := hlt
    rcases hA' _ hlt' _ _ hne with h | h
    · rw [levelPoint_crd S b.2.1 b.2.2.1] at h
      exact b.2.2.2.2.1 h
    · rw [levelPoint_step S b.2.1, levelPoint_crd S b.2.1 b.2.2.1] at h
      exact b.2.2.2.2.2 h
  · have key : ∀ i, i = c.1.1 → ∀ μ y, Qcomp (hS S) S.mT S.k inN log U i A μ (crd S i y) =
        bondSingle S c X μ (crd S c.1.1 y) := by
      rintro i rfl μ y
      rw [hA]
    have heq' : b.1.1 = c.1.1 := heq
    rw [key _ heq', bondSingle_apply]
    by_cases e : b = c
    · rw [e, Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same]
    rw [Pi.single_eq_of_ne e]
    by_cases hμ : b.1.2.2 = c.1.2.2
    · rw [hμ, Pi.single_eq_same, Pi.single_eq_of_ne]
      intro hy
      have hb : b.1.2.1 ∈ S.TL c.1.1 := heq' ▸ b.2.2.1
      have := congrArg (levelPoint S c.1.1) hy
      rw [levelPoint_crd S c.2.1 hb, levelPoint_crd S c.2.1 c.2.2.1] at this
      exact e (Subtype.ext (Prod.ext heq' (Prod.ext this hμ)))
    · rw [Pi.single_eq_of_ne hμ, Pi.zero_apply]

/-- **`Q(1)` of the spread of a value at a bond `c` of the layers is that value at `c`, and `0` at
the other bonds of the layers of scales at most that of `c`** (Core `def:operators`(i),
`eq:layers`), for a logarithm with `log 1 = 0`: `Q_{j(c)}(1)` inverts the spread
(`Qcomp_one_spreadComp`), and on `T^{(i)}`, `i < j(c)`, the spread is carried by the bonds with an
end in `Ω_{i+1}` (`carriedByBondsMeeting_Qcomp_one_spreadComp`). -/
theorem Qseq_one_layerLift [DecidableEq (LBond S)] (hlog : log 1 = 0) (b c : LBond S) (X : Mat)
    (hbc : b.scale ≤ c.scale) :
    Qseq S inN log 1 (layerLift S c X) b = (Pi.single c X : LBond S → Mat) b :=
  Qseq_apply_of_Qcomp_eq_bondSingle (Qcomp_one_spreadComp hlog _ c.2.1 _)
    (carriedByBondsMeeting_Qcomp_one_spreadComp hlog _ c.2.1 _
      (carriedByBondsMeeting_bondSingle c X)) hbc

variable (S) in
/-- **`Q(1)` of a sequence is onto** (Core `def:operators`(i); the definiteness of `QG(1)Q^*` in
`thm:landau-operators`(iv) and Supplement `S-prop:current-terms`(c) rest on it), for every
sequence of domains and a logarithm with `log 1 = 0`.  The spreads `E_c` of the values at the
bonds of the layers (`layerLift`) satisfy `(Q(1) E_c X)(b) = δ_{bc}X` for `j(b) ≤ j(c)`
(`Qseq_one_layerLift`), so that `Q(1) ∘ Σ_c E_c` is unitriangular for the scales of the layers
(`LinearMap.surjective_of_unitriangular`).  Core `prop:constraint-chart`(iii) proves the
ontoness on the `𝔤`-valued forms at the fields with small plaquettes under `RM ≥ 4L`, by test
fields (upstream's `RetainedVariational.retained_Qseq_surjective_torus`); this is the case
`U = 1`, without `RM ≥ 4L`, for matrix-valued forms, by another route (ours). -/
theorem surjective_Qseq_one (hlog : log 1 = 0) : Function.Surjective (Qseq S inN log 1) := by
  classical
  exact LinearMap.surjective_of_unitriangular _ (layerLift S) LBond.scale
    fun b c X hbc ↦ Qseq_one_layerLift hlog b c X hbc

variable (S) in
/-- **`Q(1)` of a sequence maps the `𝔤`-valued forms onto the `𝔤`-valued functions on the bonds
of the layers** (Core `prop:constraint-chart`(iii) at `U = 1`, there under `RM ≥ 4L`; upstream's
`RetainedVariational.retained_Qseq_surjective_torus`), for every sequence of domains and a
logarithm with `log 1 = 0`.  For a preimage `A` of `ξ` (`surjective_Qseq_one`), the real
projection `PA` onto `𝔤` is one too, as `Q(1)` commutes with the pointwise real-linear maps
(`Qseq_one_map`) and `Pξ = ξ`. -/
theorem exists_Qseq_one_eq_of_forall_mem_lie {G : GaugeGroup N} (hG : G.LieInput)
    (hlog : log 1 = 0) {ξ : LBond S → Mat} (hξ : ∀ c, ξ c ∈ G.lie) :
    ∃ A : Form1 N (N0 S), (∀ μ x, A μ x ∈ G.lie) ∧ Qseq S inN log 1 A = ξ := by
  obtain ⟨A, hA⟩ := surjective_Qseq_one S hlog ξ
  let P : Mat →ₗ[ℝ] Mat := GaugeGroup.LieSpace.val ∘ₗ GaugeGroup.LieSpace.proj hG
  refine ⟨fun μ x ↦ P (A μ x), fun μ x ↦ GaugeGroup.LieSpace.val_mem _, ?_⟩
  rw [Qseq_one_map S hlog P A, hA]
  funext c
  simp [P, GaugeGroup.LieSpace.proj_eq_mk (hξ c)]

end SequenceAverages

end CoreLean
