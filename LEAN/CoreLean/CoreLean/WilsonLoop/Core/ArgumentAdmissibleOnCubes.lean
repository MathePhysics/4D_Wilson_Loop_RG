module

public import CoreLean.AA6c
public import CoreLean.GridBIW2
public import CoreLean.LAStepFamilies
public import CoreLean.LAVIe
public import CoreLean.WilsonLoop.Core.AdmissibleOldSequence
public import CoreLean.WilsonLoop.Core.EnlargeSitesDistance
public import CoreLean.WilsonLoop.Core.ExplicitConditionsTransport
public import CoreLean.WilsonLoop.Core.LabelDataOrdersAction
public import CoreLean.WilsonLoop.Core.LayerPairSpace
public import CoreLean.WilsonLoop.Core.LevelRegularFamily
public import CoreLean.WilsonLoop.Core.LocalisedComparison
public import CoreLean.WilsonLoop.Core.LocalisationFamilies
public import CoreLean.WilsonLoop.Core.PairQuadAdmissible
public import CoreLean.WilsonLoop.Core.PairSpaceBridge
public import CoreLean.WilsonLoop.Core.ParameterFieldOnCubes
public import CoreLean.WilsonLoop.Core.ReferenceFieldLemmas
public import CoreLean.WilsonLoop.Core.StageCellGauge
public import CoreLean.WilsonLoop.Core.WalkSupports
public import CoreLean.WilsonLoop.Lattice.ConfigCastSupport

/-!
# Arguments over a regular gauge field, and the first frame of a chain

The first field of the chain at a pair (Core `def:chain-fields`) is formed at the pair `(𝐔, 𝐉)`
itself, and it is defined if the quadruple `(𝐔, K, ψ, p'')` of the pair is admissible on the cubes
of the field.  This is `lem:argument-admissible`(ii), for `𝐔 = e^{ia₀A'}U` over a gauge field `U`
which satisfies `eq:argument-regular`.  This file constructs the frame, derives the hypotheses of
the lemma from the explicit conditions of `def:evaluation-pairs`, states the lemma on cubes, and
obtains from it the conditions of `prop:parameter-field` on the pair
(`DomainSeq.IsCubeFieldDefined`).

## Main definitions

* `SecondEntryForms.restrictCells`: forms continued by `0` off the plaquettes and sites of a set.
* `PairOn.frame`: the frame `(𝐔, K, ψ, p'')` of a pair with forms, with the transformation `1`.
* `DomainSeq.IsRegularArgument`: an argument over a regular gauge field, with its sizes.
* `DomainSeq.argumentQuadMix`: the quadruples `q_z` of an argument, with
  `DomainSeq.IsRegularArgument.argumentQuadMix_one`: `q_1` is that of the frame.
* `ArgumentNumbers`: the numbers `c'₅`, `B'₂`, `M₁` of `lem:argument-admissible`, and its
  hypotheses: `ArgumentNumbers.IsSmall`, `ArgumentNumbers.IsWalkFor`, and both together for the
  families of a field, `ArgumentNumbers.AdmitsArguments`.
* `ArgumentNumbers.Supplies`: the statement of `lem:argument-admissible`(ii) for given numbers.

## Main statements

* `IsLayerPairRep.isRegularArgument`: the explicit conditions give a regular argument.
* `DomainSeq.IsRegularArgument.ofCurrent`: the pair `(U, J(U))` of a regular gauge field, and
  `DomainSeq.IsRegularArgument.trivial` for the trivial pair.
* `ArgumentNumbers.exists_supplies`: `lem:argument-admissible`(ii) on cubes, for a pair given on the
  support of the walks, from `WalkFamilies.argument_admissible_ii_T`.
* `ArgumentNumbers.Supplies.admissible_frame`: the frame is admissible for the local domains of the
  families of a field; `ArgumentNumbers.Supplies.isCubeFieldDefined`: the conditions of
  `prop:parameter-field` hold in the frame.
* `ArgumentNumbers.exists_isSmall`, `ArgumentNumbers.isWalkFor`,
  `ArgumentNumbers.admitsArguments_of_isSupplied`: the numerical hypotheses can be met.

## Implementation notes

* **The order of the numbers** is that of the Core: `c'₅`, `B'₂`, `m₁` depend on `L` and `G`; then
  the block size `L^w` of the walks, with `w ≥ m₁ + 4`; then the radii `c_E`, `γ` of the local
  domains; then the sizes `t`, `α`, `γ₀` of the arguments, which have to be small against
  `M_⋆ = (2R_W + 20)LM_w + 2M₁`, not against the block size `M` of the domains.
* **The units.**  The regular fields bound the plaquettes of `Ω_j` in the units `a_j`.  A plaquette
  whose base lies in the layer `j` has its corners in `Ω_{j-1}`, so in the units `a(x)` of
  `lem:argument-admissible` the constant is `L³t`.  This is why `L³t` stands in
  `ArgumentNumbers.IsSmall`.
* **The remainder `p''`** is `0` at the bonds which are not interior to the cubes `Z` of the field,
  since a frame is compared at all bonds of `Z`.  So the frame depends on `Z`.
* **The order `n`** satisfies `n ≤ k` in `ArgumentNumbers.IsWalkFor`, as for the operations of
  `prop:membership-operation`, where the Core uses the lemma.
* **The support.**  A pair of a term is given on the support of its label only.  So the lemma asks
  for the pair on `Z^∼ ∩ W₀`, where `W₀` contains the cubes of the walks with a margin.

## References

* Core `lem:argument-admissible`, `eq:argument-regular`, `eq:argument-admissible-step`,
  `prop:membership-operation`, `def:chain-entries`(i), `def:evaluation-pairs`,
  `prop:parameter-field`, `lem:frame-admissible`.
-/

@[expose] public section

open Finset Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open WalkBridge WalkFamilies

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Forms continued by zero -/

namespace SecondEntryForms

variable {m : ℕ} [NeZero m] {G : GaugeGroup N} {a : ℂ} {U : Config N m} {X : Finset (Site m)}
  {J : WilsonLoop.bondsIn X → Matrix (Fin N) (Fin N) ℂ} {F : SecondEntryForms N m}

/-- **`K` and `ψ` continued by `0`** off the plaquettes and the sites of `X`. -/
def restrictCells (F : SecondEntryForms N m) (X : Finset (Site m)) : SecondEntryForms N m :=
  ⟨(F.restrictK X).K, fun x ↦ if x ∈ X then F.ψ x else 0, F.p⟩

/-- The continued `K` has values in `𝔤ᶜ` everywhere. -/
theorem IsFormOf.restrictCells_K_mem (hG : G.LieInput) (hF : F.IsFormOf G a U X J) (μ ν : Fin 4)
    (x : Site m) : (F.restrictCells X).K μ ν x ∈ G.lieC := by
  change (if plaqCorners x μ ν ⊆ X then F.K μ ν x else 0) ∈ G.lieC
  split_ifs with h
  · exact hF.K_mem x μ ν h
  · exact (G.lieCSubmodule hG).zero_mem

/-- The continued `ψ` has values in `𝔤ᶜ` everywhere. -/
theorem IsFormOf.restrictCells_ψ_mem (hG : G.LieInput) (hF : F.IsFormOf G a U X J) (x : Site m) :
    (F.restrictCells X).ψ x ∈ G.lieC := by
  change (if x ∈ X then F.ψ x else 0) ∈ G.lieC
  split_ifs with h
  · exact hF.ψ_mem x h
  · exact (G.lieCSubmodule hG).zero_mem

/-- The continued `K` is antisymmetric everywhere. -/
theorem IsFormOf.restrictCells_K_antisymm (hF : F.IsFormOf G a U X J) (μ ν : Fin 4) (x : Site m) :
    (F.restrictCells X).K μ ν x = -(F.restrictCells X).K ν μ x :=
  hF.restrictK_K_antisymm ν μ x

/-- The forms continued by `0` are forms of the same second entry. -/
theorem IsFormOf.restrictCells (hF : F.IsFormOf G a U X J) :
    (F.restrictCells X).IsFormOf G a U X J where
  K_mem := hF.restrictK.K_mem
  K_antisymm := hF.restrictK.K_antisymm
  ψ_mem x hx := by
    change (if x ∈ X then F.ψ x else 0) ∈ G.lieC
    rw [ite_eq_left hx]
    exact hF.ψ_mem x hx
  p_mem := hF.p_mem
  eq b hb := by
    obtain ⟨k₁, k₂⟩ := mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)
    have e₁ : (F.restrictCells X).ψ b.2 = F.ψ b.2 := ite_eq_left k₁
    have e₂ : (F.restrictCells X).ψ (b.2 + unit m b.1) = F.ψ (b.2 + unit m b.1) := ite_eq_left k₂
    have e₃ : D0 a U (F.restrictCells X).ψ b.1 b.2 = D0 a U F.ψ b.1 b.2 := by
      simp only [D0, Dfw, e₁, e₂]
    rw [e₃]
    exact hF.restrictK.eq b hb

/-- The remainder `p''` has values in `𝔤ᶜ`, for `K`, `ψ`, `𝐉` with values in `𝔤ᶜ` and a
configuration with values in `Gᶜ`. -/
theorem withConfig_p_mem (hG : G.LieInput) (hU : ∀ μ x, U μ x ∈ G.complexified)
    (hK : ∀ μ ν x, F.K μ ν x ∈ G.lieC) (hψ : ∀ x, F.ψ x ∈ G.lieC) (hJ : ∀ b, J b ∈ G.lieC)
    (μ : Fin 4) (x : Site m) : (F.withConfig a U X J).p μ x ∈ G.lieC := by
  by_cases hb : (μ, x) ∈ innerBondsIn X
  · rw [withConfig_p_of_mem hb]
    exact (G.lieCSubmodule hG).sub_mem ((G.lieCSubmodule hG).sub_mem (hJ _)
      (Ds2_mem a hG hU hK _ _)) (D0_mem hG hU hψ _ _)
  · rw [withConfig_p_of_notMem hb]
    exact (G.lieCSubmodule hG).zero_mem

end SecondEntryForms

/-! ### The frame of a pair with forms -/

/-- **The frame `(𝐔, K, ψ, p'')` of a pair `(𝐔, 𝐉)` with forms** (Core
`lem:argument-admissible`(ii), `def:chain-entries`(i)): the configuration of the pair, `K` and `ψ`
continued by `0` off `W`, the remainder `p'' = 𝐉 - D^*_𝐔 K - D_𝐔 ψ` at the interior bonds of `X`
and `0` at the other bonds, and the transformation `1`. -/
def PairOn.frame {m : ℕ} [NeZero m] {W : Finset (Site m)} (q : PairOn N W) (a : ℂ)
    (F : SecondEntryForms N m) (X : Finset (Site m)) : PairFrame N m where
  config := q.toConfig
  K := (F.restrictCells W).K
  ψ := (F.restrictCells W).ψ
  p := ((F.restrictCells W).withConfig a q.toConfig X fun b ↦ q.toForm b.1.1 b.1.2).p
  gauge := 1

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)

/-- **The quadruple `q_z` of an argument** (Core `lem:argument-admissible`(ii),
`lem:space-admissible`): `(e^{ia₀(A'_R + izA'_I)}U, K_R + izK_I, ψ_R + izψ_I, p''_R + izp''_I)`,
with `X_R = ½(X + X^*)` and `X_I = (1/2i)(X - X^*)`, formed from `A'` on the bonds of `W` and the
forms of the frame `(𝐔, K, ψ, p'')` of the pair (upstream's `Quad.mix`). -/
def argumentQuadMix [NeZero R] {G : GaugeGroup N} {W : Finset (Site S.size)} (q : PairOn N W)
    (U : SupportField G W) (A' : Form1 N S.size) (F : SecondEntryForms N S.size)
    (X : Finset (Site S.size)) (z : ℂ) : Quad D.toSeqDom N :=
  Quad.mix ((U.extend 1).toConfig.cast D.size_eq_N0)
    (Form1.cast D.size_eq_N0 (Form1.restrictOn (· ∈ W) A'))
    ((q.frame (S.spacing 0) F X).toQuad D).K ((q.frame (S.spacing 0) F X).toQuad D).ψ
      ((q.frame (S.spacing 0) F X).toQuad D).p z

/-! ### Arguments over a regular gauge field -/

/-- **An argument over a regular gauge field** (Core `lem:argument-admissible`): a pair
`q = (𝐔, 𝐉)` on `W` over a gauge field `U` on `W`, with a form `A'` and the forms
`F = (K, ψ, p)`, for a sequence with `Ω_{n+1} = ∅` and in its units `a(x)`:

* `U` satisfies `eq:argument-regular` with the constant `t`;
* `𝐔 = e^{ia₀A'}U` on the bonds of `W`, with `a(x)‖A'(x)‖ ≤ α` and `a(x)²‖(∇_U A')(x)‖ ≤ α` at the
  bonds and the plaquettes of `W` with their base in `Z`;
* `𝐉 = D^*_U K + D_U ψ + p` at the interior bonds of `W`, and the five numbers of
  `eq:local-divergence-size` are at most `γ₀` on every layer of `W`. -/
structure IsRegularArgument {G : GaugeGroup N} (hG : G.LieInput) (n : ℕ) (βd t α γ₀ : ℝ)
    (Z : Finset (Site S.size)) {W : Finset (Site S.size)} (q : PairOn N W) (U : SupportField G W)
    (A' : Form1 N S.size) (F : SecondEntryForms N S.size) : Prop where
  /-- The gauge field is regular. -/
  regular : U ∈ regularFields D W hG t
  /-- `𝐔 = e^{ia₀A'}U`. -/
  eq : ∀ b, q.U b = expU ((I * S.spacing 0) • A' b.1.1 b.1.2) * (U b : GLN)
  /-- The form has values in `𝔤ᶜ`. -/
  form_mem : ∀ b ∈ bondsIn W, A' b.1 b.2 ∈ G.lieC
  /-- The form is small at the bonds of `W` with their base in `Z`, in the units. -/
  form_le : ∀ x ∈ Z, ∀ μ, (μ, x) ∈ bondsIn W → D.spacingAt x * ‖A' μ x‖ ≤ α
  /-- The covariant differences of the form are small at the plaquettes of `W` with their base in
  `Z`, in the units. -/
  grad_le : ∀ x ∈ Z, ∀ μ ν, plaqCorners x μ ν ⊆ W →
    D.spacingAt x ^ 2 * ‖Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig μ (A' ν) x‖ ≤ α
  /-- The second entry has values in `𝔤ᶜ`. -/
  J_mem : ∀ b, q.J b ∈ G.lieC
  /-- The second entry in divergence form. -/
  forms : F.IsFormOf G (S.spacing 0) (U.extend 1).toConfig W q.J
  /-- The sizes of the forms. -/
  size : ∀ m ≤ n, F.IsOfSizeOn (U.extend 1).toConfig W (layerOf D.Ω n W m) m βd γ₀

namespace IsRegularArgument

variable {D} {G : GaugeGroup N} {hG : G.LieInput} {n : ℕ} {βd t α γ₀ : ℝ}
  {Z W : Finset (Site S.size)} {q : PairOn N W} {U : SupportField G W} {A' : Form1 N S.size}
  {F : SecondEntryForms N S.size}

/-- **The trivial pair is a regular argument** over the gauge field `1`, for all numbers. -/
theorem trivial [NeZero N] (ht : 0 ≤ t) (hα : 0 ≤ α) (hγ₀ : 0 ≤ γ₀) :
    D.IsRegularArgument hG n βd t α γ₀ Z (PairOn.trivial : PairOn N W) 1 0 0 where
  regular := one_mem_regularFields ht
  eq b := by simp
  form_mem _ _ := (G.lieCSubmodule hG).zero_mem
  form_le _ _ _ _ := by simpa using hα
  grad_le _ _ _ _ _ := by simpa [Dfw, Ad] using hα
  J_mem _ := (G.lieCSubmodule hG).zero_mem
  forms := SecondEntryForms.isFormOf_zero G _ _ W
  size _ _ := .zero _ _ _ _ _ hγ₀

/-- **The pair `(U, J(U))` of a regular gauge field is a regular argument over `U`** (Core
`def:chain-entries`(iii), the current `J(U)` of a base), with `A' = 0` and the forms `(0, 0, J(U))`.
The regular fields have the current bounded by `t/a_j³` at the bonds with both ends in `Ω_j`; a
bond with its base in the layer `m` has its other end in `Ω_{m-1}`, which gives `γ₀ = L³t`. -/
theorem ofCurrent [NeZero R] [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hU : U ∈ regularFields D W hG t) (hn : n ≤ S.k) (ht : 0 ≤ t) :
    D.IsRegularArgument hG n βd t 0 ((S.L : ℝ) ^ 3 * t) Z
      (PairOn.ofCurrent (S.spacing 0) hG W (U.extend 1).toConfig) U 0
        ⟨0, 0, current (S.spacing 0 : ℂ) hG (U.extend 1).toConfig⟩ := by
  have hJ := current_mem (S.spacing 0 : ℂ) hG (U := (U.extend 1).toConfig)
    fun μ x ↦ G.carrier_le_complexified ((U.extend 1) μ x).2
  have h₀ : 0 ≤ (S.L : ℝ) ^ 3 * t := by positivity
  refine
    { regular := hU
      eq := fun b ↦ by
        simp [PairOn.ofCurrent, SupportField.extend_of_mem 1 U b.2]
      form_mem := fun _ _ ↦ (G.lieCSubmodule hG).zero_mem
      form_le := fun _ _ _ _ ↦ by simp
      grad_le := fun _ _ _ _ _ ↦ by simp [Dfw, Ad]
      J_mem := fun b ↦ hJ _ _
      forms :=
        { K_mem := fun _ _ _ _ ↦ (G.lieCSubmodule hG).zero_mem
          K_antisymm := fun _ _ _ _ ↦ by simp
          ψ_mem := fun _ _ ↦ (G.lieCSubmodule hG).zero_mem
          p_mem := fun b _ ↦ hJ _ _
          eq := fun b hb ↦ by simp [PairOn.ofCurrent, Ds2, Dbw, D0, Dfw, Ad] }
      size := fun m hm ↦ ?_ }
  have h := SecondEntryForms.IsOfSizeOn.zero (S := S) (U.extend 1).toConfig W
    (layerOf D.Ω n W m) m βd h₀
  refine { h with p_le := fun b hb hbm ↦ ?_ }
  obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 (innerBondsIn_subset_bondsIn W hb)
  have hm' := (mem_inter.1 (layerOf_subset_inter D.Ω W hm hbm)).2
  -- both ends of the bond lie in `Ω_j`, `j = m - 1`
  have hend : b ∈ bondsIn (D.Ω (m - 1)) := by
    obtain ⟨ν, hν⟩ : ∃ ν, b.1 ≠ ν := (exists_ne b.1).imp fun _ h ↦ h.symm
    have hsc := D.sc_le_succ_of_mem_plaqCorners (p := (b.2, b.1, ν)) hν
      (y := b.2 + unit _ b.1) (z := b.2) (by simp [plaqCorners]) (mem_plaqCorners_self ..)
    have hx := (D.toDomSeq.mem_iff b.2 m).1 (D.mem_toDomSeq_Ω.2 hm')
    exact mem_bondsIn.2 ⟨D.Ω_anti (Nat.sub_le m 1) hm',
      D.mem_toDomSeq_Ω.1 ((D.toDomSeq.mem_iff _ _).2 (by omega))⟩
  have hc := hU.2 (m - 1) (by omega) b hb hend
  rw [le_div_iff₀ (pow_pos (S.spacing_pos _) 3)] at hc
  have hsp : S.spacing m ≤ S.L * S.spacing (m - 1) := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · exact le_mul_of_one_le_left (S.spacing_pos _).le (by exact_mod_cast S.L_pos)
    · rw [← S.spacing_succ, Nat.sub_add_cancel h]
  calc S.spacing m ^ 3 * ‖current (S.spacing 0 : ℂ) hG (U.extend 1).toConfig b.1 b.2‖
      ≤ (S.L * S.spacing (m - 1)) ^ 3 *
        ‖current (S.spacing 0 : ℂ) hG (U.extend 1).toConfig b.1 b.2‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (S.spacing_pos m).le hsp 3) (norm_nonneg _)
    _ ≤ (S.L : ℝ) ^ 3 * t := by
        rw [mul_pow, mul_assoc, mul_comm (S.spacing _ ^ 3)]
        exact mul_le_mul_of_nonneg_left hc (by positivity)

/-! #### The frame of a regular argument -/

variable (h : D.IsRegularArgument hG n βd t α γ₀ Z q U A' F) (X : Finset (Site S.size))
include h

/-- **`q_1 = (𝐔, K, ψ, p'')`** (Core `lem:argument-admissible`(ii)), on the lattice of any sequence:
at `z = 1` the quadruple `q_z` is that of the frame. -/
theorem argumentQuadMix_one {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} [NeZero R']
    (D' : DomainSeq S e' he' R') :
    D'.argumentQuadMix q U A' F X 1 = (q.frame (S.spacing 0) F X).toQuad D' := by
  simp only [argumentQuadMix, Quad.mix, Quad.move, mixMat_one]
  rw [D'.a0_toSeqDom, PairOn.moveC_cast_eq D'.size_eq_N0 h.eq]
  rfl

/-- The configuration of the pair has values in `Gᶜ`. -/
theorem toConfig_mem [CompactSpace G.carrier] [ConnectedSpace G.carrier] (μ : Fin 4)
    (x : Site S.size) : q.toConfig μ x ∈ G.complexified := by
  refine PairOn.toConfig_mem (fun b ↦ ?_) μ x
  rw [h.eq b]
  exact G.complexified.mul_mem (Subgroup.subset_closure ⟨(S.spacing 0 : ℂ) • A' b.1.1 b.1.2,
    (G.lieCSubmodule hG).smul_mem _ (h.form_mem b.1 b.2), by rw [mul_smul]⟩)
      (G.carrier_le_complexified (U b).2)

/-- The entry `p''` of the frame has values in `𝔤ᶜ`. -/
theorem frame_p_mem [CompactSpace G.carrier] [ConnectedSpace G.carrier] (μ : Fin 4)
    (x : Site S.size) : (q.frame (S.spacing 0) F X).p μ x ∈ G.lieC := by
  have hJ (b : Fin 4 × Site S.size) : q.toForm b.1 b.2 ∈ G.lieC := by
    by_cases hW : b ∈ bondsIn W
    · rw [PairOn.toForm_of_mem q hW]
      exact h.J_mem _
    · rw [PairOn.toForm_of_notMem q hW]
      exact (G.lieCSubmodule hG).zero_mem
  exact SecondEntryForms.withConfig_p_mem (F := F.restrictCells W) (U := q.toConfig) (X := X)
    (J := fun b ↦ q.toForm b.1.1 b.1.2) (a := S.spacing 0) hG h.toConfig_mem
      (h.forms.restrictCells_K_mem hG) (h.forms.restrictCells_ψ_mem hG) (fun b ↦ hJ b.1) μ x

end IsRegularArgument

end DomainSeq

/-- **The explicit conditions of the constructions give a regular argument** (Core
`def:evaluation-pairs`(E1), (E3), (E4); the first paragraph of the proof of
`prop:membership-operation`): the restriction to `W` of a pair on `X ⊇ W` with the representative
`(U, A', F)` on the layers of `D`, if the restriction of `U` is regular on `W`, and `α`, `γ₀` bound the forms and the second entries on every layer.
The conditions do not bound the current of `U`, which is a part of the regularity. -/
theorem IsLayerPairRep.isRegularArgument {C : CubeSystem} {G : GaugeGroup N} {hG : G.LieInput}
    {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R] {D : DomainSeq C.toScales e he R} {βd Br : ℝ}
    {n : ℕ} {bd : LayerBounds} {X W Z : Finset (Site C.size)} {q : PairOn N X}
    {U : SupportField G X} {A' : Form1 N C.size} {F : SecondEntryForms N C.size}
    (h : IsLayerPairRep C G βd Br D.Ω n bd q U A' F) (hW : W ⊆ X) (hn : n ≤ C.k)
    (hΩ : D.Ω (n + 1) = ∅) {t α γ₀ : ℝ}
    (hU : SupportField.restrict W (U.extend 1) ∈ regularFields D W hG t)
    (hα : ∀ m ≤ n, bd.form m ≤ α)
    (hγ₀ : ∀ m ≤ n, bd.size m ≤ γ₀) :
    D.IsRegularArgument hG n βd t α γ₀ Z (q.restrict hW) (SupportField.restrict W (U.extend 1))
      A' F := by
  have h' := h.restrict hW hn
  have hsc (x : Site C.size) : D.toDomSeq.sc x ≤ n := D.sc_le_of_notMem (by simp [hΩ])
  have hlayer {x : Site C.size} (hx : x ∈ W) : x ∈ layerOf D.Ω n W (D.toDomSeq.sc x) := by
    have := D.mem_layerOf_univ_min_sc n x
    rw [min_eq_left (hsc x)] at this
    unfold layerOf at this ⊢
    split_ifs at this ⊢ <;> exact mem_inter.2 ⟨hx, (mem_inter.1 this).2⟩
  refine
    { regular := hU
      eq := h'.eq
      form_mem := h'.form_mem
      form_le := fun x _ μ hb ↦ ?_
      grad_le := fun x _ μ ν hp ↦ ?_
      J_mem := h'.J_mem
      forms := h'.forms
      size := fun m hm ↦ (h'.size m hm).mono_const (hγ₀ m hm) }
  · exact (h'.form_le _ (hsc x) (μ, x) hb (hlayer (mem_bondsIn.1 hb).1)).trans (hα _ (hsc x))
  · exact (h'.grad_le _ (hsc x) x (hlayer (hp (mem_plaqCorners_self ..))) μ ν hp).trans
      (hα _ (hsc x))

/-! ### An argument in the units of a second sequence

The walks run on a sequence `D'` with `Ω'_i ⊆ Ω_i`.  Its units `a'(x)` are at most those of `D`, and
the conditions of an argument hold in them. -/

namespace DomainSeq

/-- The unit of a layer is at most `L` times the unit of the layer below. -/
private theorem spacing_le_mul_spacing_pred (S : Scales) (m : ℕ) :
    S.spacing m ≤ S.L * S.spacing (m - 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · exact le_mul_of_one_le_left (S.spacing_pos _).le (by exact_mod_cast S.L_pos)
  · rw [← S.spacing_succ, Nat.sub_add_cancel h]

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R R' : ℕ} {D : DomainSeq S e he R}
  {D' : DomainSeq S e he R'}

/-- The scales of a sequence with smaller domains are smaller. -/
theorem sc_le_sc_of_Ω_subset (hΩ : ∀ i, D'.Ω i ⊆ D.Ω i) (x : Site S.size) :
    D'.toDomSeq.sc x ≤ D.toDomSeq.sc x :=
  (D.toDomSeq.mem_iff x _).1 (D.mem_toDomSeq_Ω.2 (hΩ _
    (D'.mem_toDomSeq_Ω.1 ((D'.toDomSeq.mem_iff x _).2 le_rfl))))

/-- The corners of a plaquette lie in the domain one layer below that of each corner. -/
theorem mem_Ω_pred_of_mem_plaqCorners [NeZero R'] {x y z : Site S.size} {μ ν : Fin 4}
    (hμν : μ ≠ ν) (hy : y ∈ plaqCorners x μ ν) (hz : z ∈ plaqCorners x μ ν) :
    z ∈ D'.Ω (D'.toDomSeq.sc y - 1) := by
  have h : D'.toDomSeq.sc y ≤ D'.toDomSeq.sc z + 1 :=
    D'.sc_le_succ_of_mem_plaqCorners (p := (x, μ, ν)) hμν (y := z) (z := y) hz hy
  exact D'.mem_toDomSeq_Ω.1 ((D'.toDomSeq.mem_iff z _).2 (by omega))

namespace IsRegularArgument

variable {G : GaugeGroup N} {hG : G.LieInput} {n : ℕ} {βd t α γ₀ : ℝ}
  {Z W : Finset (Site S.size)} {q : PairOn N W} {U : SupportField G W} {A' : Form1 N S.size}
  {F : SecondEntryForms N S.size}

/-- The plaquettes of the gauge field in the units of the second sequence, with `L³t`. -/
theorem hs_plaq_sub_one_le [NeZero R'] (h : D.IsRegularArgument hG n βd t α γ₀ Z q U A' F)
    (hΩ : ∀ i, D'.Ω i ⊆ D.Ω i) (ht : 0 ≤ t) {x : Site S.size} (hk : D'.toDomSeq.sc x ≤ S.k)
    {μ ν : Fin 4} (hμν : μ ≠ ν) (hx : plaqCorners x μ ν ⊆ W) :
    hs (((plaq (U.extend 1).toConfig μ ν x : GLN) : Mat) - 1) ≤
      (S.L : ℝ) ^ 3 * t * (S.spacing 0 / D'.spacingAt x) ^ 2 := by
  have h₁ : (plaqDev (U.extend 1) (x, μ, ν) : ℝ) ≤
      t * (S.spacing 0 / S.spacing (D'.toDomSeq.sc x - 1)) ^ 2 :=
    plaqDev_extend_le_of_mem_plaqFields D ht (U := U) h.regular.1 1
      (j := D'.toDomSeq.sc x - 1) (by omega) (x := x) (ν := μ) (ρ := ν)
      fun z hz ↦ mem_inter.2 ⟨hx hz,
        hΩ _ (mem_Ω_pred_of_mem_plaqCorners hμν (mem_plaqCorners_self x μ ν) hz)⟩
  rw [coe_plaqDev] at h₁
  refine h₁.trans ?_
  have h0 := S.spacing_pos 0
  have hb := S.spacing_pos (D'.toDomSeq.sc x - 1)
  have hc := S.spacing_pos (D'.toDomSeq.sc x)
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have h₂ : S.spacing 0 / S.spacing (D'.toDomSeq.sc x - 1) ≤
      S.L * (S.spacing 0 / S.spacing (D'.toDomSeq.sc x)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hb hc]
    linarith only [mul_le_mul_of_nonneg_left
      (spacing_le_mul_spacing_pred S (D'.toDomSeq.sc x)) h0.le]
  have h₃ : 0 ≤ t * (S.spacing 0 / S.spacing (D'.toDomSeq.sc x)) ^ 2 := by positivity
  calc t * (S.spacing 0 / S.spacing (D'.toDomSeq.sc x - 1)) ^ 2
      ≤ t * (S.L * (S.spacing 0 / S.spacing (D'.toDomSeq.sc x))) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ 2) ht
    _ = (S.L : ℝ) ^ 2 * (t * (S.spacing 0 / S.spacing (D'.toDomSeq.sc x)) ^ 2) := by ring
    _ ≤ (S.L : ℝ) ^ 3 * (t * (S.spacing 0 / S.spacing (D'.toDomSeq.sc x)) ^ 2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by norm_num)) h₃
    _ = (S.L : ℝ) ^ 3 * t * (S.spacing 0 / D'.spacingAt x) ^ 2 := by
        rw [spacingAt]; ring

/-- The current of the gauge field in the units of the second sequence, with `L³t`. -/
theorem current_le [NeZero R'] (h : D.IsRegularArgument hG n βd t α γ₀ Z q U A' F)
    (hΩ : ∀ i, D'.Ω i ⊆ D.Ω i) {μ : Fin 4} {x : Site S.size} (hk : D'.toDomSeq.sc x ≤ S.k)
    (hb : (μ, x) ∈ innerBondsIn W) :
    D'.spacingAt x ^ 3 * ‖current (S.spacing 0 : ℂ) hG (U.extend 1).toConfig μ x‖ ≤
      (S.L : ℝ) ^ 3 * t := by
  obtain ⟨ν, hν⟩ : ∃ ν, μ ≠ ν := (exists_ne μ).imp fun _ h ↦ h.symm
  have hx₀ : x ∈ plaqCorners x μ ν := mem_plaqCorners_self x μ ν
  have hend : (μ, x) ∈ bondsIn (D.Ω (D'.toDomSeq.sc x - 1)) := mem_bondsIn.2
    ⟨hΩ _ (mem_Ω_pred_of_mem_plaqCorners hν hx₀ hx₀),
      hΩ _ (mem_Ω_pred_of_mem_plaqCorners hν hx₀ (by simp [plaqCorners]))⟩
  have hc := h.regular.2 (D'.toDomSeq.sc x - 1) (by omega) (μ, x) hb hend
  rw [le_div_iff₀ (pow_pos (S.spacing_pos _) 3)] at hc
  calc D'.spacingAt x ^ 3 * ‖current (S.spacing 0 : ℂ) hG (U.extend 1).toConfig μ x‖
      ≤ (S.L * S.spacing (D'.toDomSeq.sc x - 1)) ^ 3 *
        ‖current (S.spacing 0 : ℂ) hG (U.extend 1).toConfig μ x‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (S.spacing_pos _).le
          (spacing_le_mul_spacing_pred S (D'.toDomSeq.sc x)) 3) (norm_nonneg _)
    _ = (S.L : ℝ) ^ 3 * (‖current (S.spacing 0 : ℂ) hG (U.extend 1).toConfig μ x‖ *
        S.spacing (D'.toDomSeq.sc x - 1) ^ 3) := by ring
    _ ≤ (S.L : ℝ) ^ 3 * t := mul_le_mul_of_nonneg_left hc (by positivity)

/-- **The sizes of the forms, continued by `0`, in the units of the second sequence**: at every site
of `W`, at the scale of the second sequence. -/
theorem exists_isOfSizeOn (h : D.IsRegularArgument hG n βd t α γ₀ Z q U A' F)
    (hΩ : ∀ i, D'.Ω i ⊆ D.Ω i) (hn : D.Ω (n + 1) = ∅) (hγ₀ : 0 ≤ γ₀) (hβd : 0 ≤ βd)
    {x : Site S.size} (hx : x ∈ W) :
    ∃ T : Finset (Site S.size), x ∈ T ∧ (F.restrictCells W).IsOfSizeOn (U.extend 1).toConfig W T
      (D'.toDomSeq.sc x) βd γ₀ := by
  have hsc : D.toDomSeq.sc x ≤ n := D.sc_le_of_notMem (by simp [hn])
  have hlayer : x ∈ layerOf D.Ω n W (D.toDomSeq.sc x) := by
    have := D.mem_layerOf_univ_min_sc n x
    rw [min_eq_left hsc] at this
    unfold layerOf at this ⊢
    split_ifs at this ⊢ <;> exact mem_inter.2 ⟨hx, (mem_inter.1 this).2⟩
  have hs := ((h.size _ hsc).of_scale_le (sc_le_sc_of_Ω_subset hΩ x) hγ₀ hβd).mono_const
    (γ' := γ₀) (mul_le_of_le_one_left hγ₀ (pow_le_one₀
      (div_nonneg (S.spacing_pos _).le (S.spacing_pos _).le)
      ((div_le_one (S.spacing_pos _)).2 (S.spacing_monotone (sc_le_sc_of_Ω_subset hΩ x)))))
  refine ⟨_, hlayer, hs.restrictK.K_le, hs.restrictK.K_holder, fun y hy hyW ↦ ?_,
    hs.ψ_holder.congr_fun fun _ y hy ↦ ?_, hs.p_le⟩
  · change S.spacing _ ^ 2 * ‖if y ∈ W then F.ψ y else 0‖ ≤ γ₀
    rw [ite_eq_left hyW]
    exact hs.ψ_le y hy hyW
  · have hyW : LatticePaths.ofs y 0 ∈ W := hy 0 rfl
    rw [LatticePaths.ofs_zero] at hyW
    exact ite_eq_left hyW

/-- **The remainder of the frame** (Core `lem:argument-admissible`(ii), "we change the representative
of the divergence form"): at the interior bonds of `X` which are interior to `W`,
`p'' = p + (D^*_U - D^*_𝐔)K + (D_U - D_𝐔)ψ`. -/
theorem frame_p_eq (h : D.IsRegularArgument hG n βd t α γ₀ Z q U A' F) {X : Finset (Site S.size)}
    {μ : Fin 4} {x : Site S.size} (hX : (μ, x) ∈ innerBondsIn X) (hW : (μ, x) ∈ innerBondsIn W) :
    (q.frame (S.spacing 0) F X).p μ x = F.p μ x +
      (Ds2 (S.spacing 0 : ℂ) (U.extend 1).toConfig (F.restrictCells W).K μ x -
        Ds2 (S.spacing 0 : ℂ) q.toConfig (F.restrictCells W).K μ x) +
      (D0 (S.spacing 0 : ℂ) (U.extend 1).toConfig (F.restrictCells W).ψ μ x -
        D0 (S.spacing 0 : ℂ) q.toConfig (F.restrictCells W).ψ μ x) := by
  have h₁ : (q.frame (S.spacing 0) F X).p μ x =
      q.toForm μ x - Ds2 (S.spacing 0 : ℂ) q.toConfig (F.restrictCells W).K μ x -
        D0 (S.spacing 0 : ℂ) q.toConfig (F.restrictCells W).ψ μ x :=
    SecondEntryForms.withConfig_p_of_mem (F := F.restrictCells W) (a := (S.spacing 0 : ℂ))
      (U := q.toConfig) (X := X) (J := fun b ↦ q.toForm b.1.1 b.1.2) (b := (μ, x)) hX
  have h₂ : q.toForm μ x = q.J ⟨(μ, x), innerBondsIn_subset_bondsIn W hW⟩ :=
    PairOn.toForm_of_mem q (b := (μ, x)) (innerBondsIn_subset_bondsIn W hW)
  have h₃ : q.J ⟨(μ, x), innerBondsIn_subset_bondsIn W hW⟩ =
      Ds2 (S.spacing 0 : ℂ) (U.extend 1).toConfig (F.restrictCells W).K μ x +
        D0 (S.spacing 0 : ℂ) (U.extend 1).toConfig (F.restrictCells W).ψ μ x + F.p μ x :=
    h.forms.restrictCells.eq (μ, x) hW
  rw [h₁, h₂, h₃]
  abel

/-! #### The hypotheses on the torus -/

section Torus

open Lattices SeqDom SequenceAverages SequenceOperators WalkLocal RetainedSmallField PairConcrete
  LatticePaths Transports

/-- Upstream's complex lattice spacing is `a₀`. -/
theorem aC_eq_spacing {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
    (D : DomainSeq S e he R) : PairConcrete.aC D.toSeqDom = (S.spacing 0 : ℂ) := by
  rw [PairConcrete.aC, D.a0_toSeqDom]

/-- `D^*_U K` of transported fields is transported. -/
private theorem Ds2_comp_cast {m m' : ℕ} [NeZero m] [NeZero m'] (hN : m = m') (a : ℂ)
    (V : Config N m) (K : Form2 N m) (μ : Fin 4) (x : Site m) :
    Ds2 a (V.cast hN) (fun μ ν y ↦ K μ ν (y.cast hN.symm)) μ (x.cast hN) = Ds2 a V K μ x := by
  subst hN
  rfl

/-- `D_U ψ` of transported fields is transported. -/
private theorem D0_comp_cast {m m' : ℕ} [NeZero m] [NeZero m'] (hN : m = m') (a : ℂ)
    (V : Config N m) (ψ : Form0 N m) (μ : Fin 4) (x : Site m) :
    D0 a (V.cast hN) (fun y ↦ ψ (y.cast hN.symm)) μ (x.cast hN) = D0 a V ψ μ x := by
  subst hN
  rfl

/-- The sites of a set of the torus in a support are those of the set in the support. -/
theorem fineSet_inter_latSupport {S' : SeqDom} {m : ℕ} [NeZero m]
    (hN : m = SequenceAverages.N0 S') {Y' : Set (Tor (ellT S'.L S'.mT))} {Y W₀ : Finset (Site m)}
    (hY : fineSet S' Y' = Site.cast hN '' (Y : Set (Site m))) :
    fineSet S' (Y' ∩ latSupport S' {x | x.cast hN.symm ∈ W₀}) =
      Site.cast hN '' ((Y ∩ W₀ : Finset (Site m)) : Set (Site m)) := by
  ext x
  obtain ⟨y, rfl⟩ := Site.cast_surjective hN x
  have h₁ : y.cast hN ∈ fineSet S' Y' ↔ y ∈ Y := by
    rw [hY, Site.cast_mem_image_cast, Finset.mem_coe]
  have h₂ : S'.ef (y.cast hN) ∈ latSupport S' {x | x.cast hN.symm ∈ W₀} ↔ y ∈ W₀ := by
    rw [ef_mem_latSupport]
    change (y.cast hN).cast hN.symm ∈ W₀ ↔ y ∈ W₀
    rw [Site.cast_symm_cast]
  rw [Site.cast_mem_image_cast, Finset.mem_coe, Finset.mem_inter]
  exact and_congr h₁ h₂

/-- **A Hölder bound on the finite lattice gives upstream's Hölder number at a site.** -/
private theorem holderNormOn_le_of_cast {S' : SeqDom} {m : ℕ} [NeZero m]
    (hN : m = SequenceAverages.N0 S') {V : Config N m} {X T : Finset (Site m)}
    {X' : Set (Tor (ellT S'.L S'.mT))}
    (hX : fineSet S' X' = Site.cast hN '' (X : Set (Site m))) {j : ℕ} {ι : Type*} [Finite ι]
    {O : ι → Finset (Fin 4 → ℤ)} (h0 : ∀ i, (0 : Fin 4 → ℤ) ∈ O i) {f : ι → Form0 N m} {c β : ℝ}
    (hc : 0 ≤ c)
    (H : HolderBoundOn V X T (S'.L ^ j) (fun i ↦ ((O i : Finset (Fin 4 → ℤ)) : Set (Fin 4 → ℤ)))
      f c β) {x : Site m} (hx : x ∈ T)
    {P : ι → Site (SequenceAverages.N0 S') → Site (SequenceAverages.N0 S') → Prop}
    (hP : ∀ i y y', P i y y' → y = x.cast hN ∧ pairBox S' (O i) ⟨0, h0 i⟩ y y' ⊆ X') :
    holderNormOn S'.L j (V.cast hN) β (fun i y ↦ f i (y.cast hN.symm)) P ≤ c := by
  refine (holderNormOn_le_iff hc).2 fun i y y' Γ hp hne hd hΓ ↦ ?_
  obtain ⟨rfl, hbox⟩ := hP i y y' hp
  obtain ⟨x', rfl⟩ := Site.cast_surjective hN y'
  rw [CoreLean.Blocks.d1_cast] at hd ⊢
  refine (holderBoundOn_iff_cast hN S'.Lpos (f := f) (g := fun i y ↦ f i (y.cast hN.symm))
    (fun i ↦ h0 i) (fun i z ↦ by rw [Site.cast_symm_cast])).1 H i x x' Γ hx (fun z hz ↦ ?_)
      (fun e ↦ hne (e ▸ rfl)) hd hΓ
  rw [← displacement_cast hN] at hz
  have hz' := ofs_mem_fineSet_of_pairBox_subset ⟨0, h0 i⟩ hbox hz
  rw [hX, ← Site.cast_ofs hN] at hz'
  exact Finset.mem_coe.1 (Site.cast_mem_image_cast.1 hz')

variable [NeZero R'] {X₀ : Finset (Site S.size)} {X' : Set (Tor (ellT D'.toSeqDom.L D'.toSeqDom.mT))}

/-- The plaquettes of the gauge field on the torus. -/
theorem torus_plaq_le (h : D.IsRegularArgument hG n βd t α γ₀ Z q U A' F)
    (hΩ : ∀ i, D'.Ω i ⊆ D.Ω i) (ht : 0 ≤ t) (hk : ∀ x, D'.toDomSeq.sc x ≤ S.k)
    (hX : fineSet D'.toSeqDom X' = Site.cast D'.size_eq_N0 '' (X₀ : Set (Site S.size)))
    (hXW : X₀ ⊆ W) (μ ν : Fin 4) (x : Site (SequenceAverages.N0 D'.toSeqDom)) (hμν : μ ≠ ν)
    (hx : PlaqIn (fineSet D'.toSeqDom X') μ ν x) :
    hs (((plaq ((U.extend 1).toConfig.cast D'.size_eq_N0) μ ν x : GLN) : Mat) - 1) ≤
      (S.L : ℝ) ^ 3 * t *
        (SequenceAverages.a0 D'.toSeqDom / vectorBlockSpacing D'.toSeqDom x) ^ 2 := by
  obtain ⟨y, rfl⟩ := Site.cast_surjective D'.size_eq_N0 x
  rw [plaq_cast, D'.a0_toSeqDom, ← D'.spacingAt_eq_vectorBlockSpacing]
  exact h.hs_plaq_sub_one_le hΩ ht (hk y) hμν (((plaqIn_fineSet_cast_iff hX).1 hx).trans hXW)

/-- The current of the gauge field on the torus. -/
theorem torus_current_le (h : D.IsRegularArgument hG n βd t α γ₀ Z q U A' F)
    (hΩ : ∀ i, D'.Ω i ⊆ D.Ω i) (hk : ∀ x, D'.toDomSeq.sc x ≤ S.k)
    (hX : fineSet D'.toSeqDom X' = Site.cast D'.size_eq_N0 '' (X₀ : Set (Site S.size)))
    (hXW : X₀ ⊆ W) (μ : Fin 4) (x : Site (SequenceAverages.N0 D'.toSeqDom))
    (hx : IsInteriorBond D'.toSeqDom (fineSet D'.toSeqDom X') μ x) :
    vectorBlockSpacing D'.toSeqDom x ^ 3 *
      ‖current (PairConcrete.aC D'.toSeqDom) hG ((U.extend 1).toConfig.cast D'.size_eq_N0) μ x‖ ≤
        (S.L : ℝ) ^ 3 * t := by
  obtain ⟨y, rfl⟩ := Site.cast_surjective D'.size_eq_N0 x
  rw [aC_eq_spacing D', current_cast, ← D'.spacingAt_eq_vectorBlockSpacing]
  exact h.current_le hΩ (hk y) (innerBondsIn_mono hXW ((isInteriorBond_fineSet_cast_iff hX).1 hx))

/-- The form of the argument on the torus. -/
theorem torus_formBoundOn (h : D.IsRegularArgument hG n βd t α γ₀ Z q U A' F)
    (hΩ : ∀ i, D'.Ω i ⊆ D.Ω i) (hα : 0 ≤ α)
    (hX : fineSet D'.toSeqDom X' = Site.cast D'.size_eq_N0 '' (X₀ : Set (Site S.size)))
    (hXW : X₀ ⊆ W) (hXZ : X₀ ⊆ Z) :
    FormBoundOn D'.toSeqDom (fineSet D'.toSeqDom X') ((U.extend 1).toConfig.cast D'.size_eq_N0)
      (Form1.cast D'.size_eq_N0 (Form1.restrictOn (· ∈ W) A')) (2 * α) := by
  intro x hx
  obtain ⟨y, rfl⟩ := Site.cast_surjective D'.size_eq_N0 x
  have hy : y ∈ X₀ := by
    rw [hX, Site.cast_mem_image_cast] at hx
    exact Finset.mem_coe.1 hx
  have hp := D'.spacingAt_pos y
  have hle : D'.spacingAt y ≤ D.spacingAt y := spacingAt_le_of_Ω_subset hΩ y
  rw [← D'.spacingAt_eq_vectorBlockSpacing]
  have h₁ : D'.spacingAt y * ‖fun μ ↦ Form1.cast D'.size_eq_N0
      (Form1.restrictOn (· ∈ W) A') μ (y.cast D'.size_eq_N0)‖ ≤ α := by
    rw [← le_div_iff₀' hp]
    refine (pi_norm_le_iff_of_nonneg (div_nonneg hα hp.le)).2 fun μ ↦ ?_
    rw [Form1.cast_apply_cast, le_div_iff₀' hp]
    by_cases hb : (μ, y) ∈ bondsIn W
    · rw [Form1.restrictOn_apply_of_mem _ (mem_bondsIn.1 hb)]
      exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans (h.form_le y (hXZ hy) μ hb)
    · rw [Form1.restrictOn_apply_of_notMem _ fun hb' ↦ hb (mem_bondsIn.2 hb'), norm_zero, mul_zero]
      exact hα
  refine ⟨h₁.trans (by linarith only [hα]), fun μ ν hP ↦ ?_⟩
  have hPW : plaqCorners y μ ν ⊆ W := ((plaqIn_fineSet_cast_iff hX).1 hP).trans hXW
  obtain ⟨c₁, c₂, c₃, c₄⟩ := plaqCorners_subset_iff.1 hPW
  have h₂ : gradU (PairConcrete.aC D'.toSeqDom) ((U.extend 1).toConfig.cast D'.size_eq_N0)
      (Form1.cast D'.size_eq_N0 (Form1.restrictOn (· ∈ W) A')) (μ, ν) (y.cast D'.size_eq_N0) =
        Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig μ (A' ν) y := by
    rw [gradU, aC_eq_spacing D', Dfw_cast]
    simp only [Dfw]
    rw [Form1.restrictOn_apply_of_mem A' (σ := ν) (w := y) ⟨c₁, c₃⟩,
      Form1.restrictOn_apply_of_mem A' (σ := ν) (w := y + unit S.size μ) ⟨c₂, c₄⟩]
  rw [h₂]
  have h₃ := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hle 2) (norm_nonneg
    (Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig μ (A' ν) y))).trans (h.grad_le y (hXZ hy) μ ν hPW)
  linarith only [h₁, h₃]

/-- The five numbers of the forms on the torus. -/
theorem torus_localSizeAt (h : D.IsRegularArgument hG n βd t α γ₀ Z q U A' F)
    (hΩ : ∀ i, D'.Ω i ⊆ D.Ω i) (hn : D.Ω (n + 1) = ∅) (hγ₀ : 0 ≤ γ₀) (hβd : 0 ≤ βd)
    (hX : fineSet D'.toSeqDom X' = Site.cast D'.size_eq_N0 '' (X₀ : Set (Site S.size)))
    (hXW : X₀ ⊆ W) :
    LocalSizeAt (S := D'.toSeqDom) X' ((U.extend 1).toConfig.cast D'.size_eq_N0) βd γ₀
      (fun μ ν x ↦ (F.restrictCells W).K μ ν (x.cast D'.size_eq_N0.symm))
      (fun x ↦ (F.restrictCells W).ψ (x.cast D'.size_eq_N0.symm))
      (Form1.cast D'.size_eq_N0 F.p) := by
  intro x hx
  obtain ⟨y, rfl⟩ := Site.cast_surjective D'.size_eq_N0 x
  have hy : y ∈ X₀ := by
    rw [hX, Site.cast_mem_image_cast] at hx
    exact Finset.mem_coe.1 hx
  obtain ⟨T, hyT, hs⟩ := h.exists_isOfSizeOn hΩ hn hγ₀ hβd (hXW hy)
  have hp2 : 0 < S.spacing (D'.toDomSeq.sc y) ^ 2 := pow_pos (S.spacing_pos _) 2
  have hc : 0 ≤ γ₀ / S.spacing (D'.toDomSeq.sc y) ^ 2 := div_nonneg hγ₀ hp2.le
  have hK := hs.K_holder.mono hXW subset_rfl
  have hψ := hs.ψ_holder.mono hXW subset_rfl
  rw [plaqCell_eq_squareOffsets] at hK
  rw [siteCell_eq_siteOffsets] at hψ
  simp only [← D'.spacingAt_eq_vectorBlockSpacing, D'.sc_toSeqDom_cast]
  refine ⟨fun μ ν _ hP ↦ ?_, (le_div_iff₀' hp2).1 ?_, ?_, (le_div_iff₀' hp2).1 ?_, fun μ hb ↦ ?_⟩
  · rw [Site.cast_symm_cast]
    exact hs.K_le y hyT μ ν (((plaqIn_fineSet_cast_iff hX).1 hP).trans hXW)
  · exact holderNormOn_le_of_cast (S' := D'.toSeqDom) D'.size_eq_N0 hX
      (O := fun i : Fin 4 × Fin 4 ↦ squareOffsets i.1 i.2) (fun i ↦ by simp [squareOffsets])
      (f := fun i ↦ (F.restrictCells W).K i.1 i.2) hc hK hyT fun i z z' hz ↦ ⟨hz.1, hz.2.2⟩
  · rw [Site.cast_symm_cast]
    exact hs.ψ_le y hyT (hXW hy)
  · exact holderNormOn_le_of_cast (S' := D'.toSeqDom) D'.size_eq_N0 hX
      (O := fun _ : Unit ↦ siteOffsets) (fun _ ↦ by simp [siteOffsets])
      (f := fun _ ↦ (F.restrictCells W).ψ) hc hψ hyT fun i z z' hz ↦ ⟨hz.1, hz.2⟩
  · rw [Form1.cast_apply_cast]
    exact hs.p_le (μ, y) (innerBondsIn_mono hXW ((isInteriorBond_fineSet_cast_iff hX).1 hb)) hyT

open Classical in
/-- The remainder of the frame on the torus, at a bond which is interior to the smaller set `X'` if
it is interior to `Z`. -/
theorem torus_frame_p_eq (h : D.IsRegularArgument hG n βd t α γ₀ Z q U A' F)
    (hX : fineSet D'.toSeqDom X' = Site.cast D'.size_eq_N0 '' (X₀ : Set (Site S.size)))
    (hXW : X₀ ⊆ W) (hXZ : X₀ ⊆ Z) {μ : Fin 4} {x : Site (SequenceAverages.N0 D'.toSeqDom)}
    (hx : IsInteriorBond D'.toSeqDom (fineSet D'.toSeqDom (S.toTorus Z)) μ x →
      IsInteriorBond D'.toSeqDom (fineSet D'.toSeqDom X') μ x) :
    Form1.cast D'.size_eq_N0 (q.frame (S.spacing 0) F Z).p μ x =
      if IsInteriorBond D'.toSeqDom (fineSet D'.toSeqDom X') μ x then
        Form1.cast D'.size_eq_N0 F.p μ x +
          (Ds2 (PairConcrete.aC D'.toSeqDom) ((U.extend 1).toConfig.cast D'.size_eq_N0)
              (fun μ ν x ↦ (F.restrictCells W).K μ ν (x.cast D'.size_eq_N0.symm)) μ x -
            Ds2 (PairConcrete.aC D'.toSeqDom) (q.toConfig.cast D'.size_eq_N0)
              (fun μ ν x ↦ (F.restrictCells W).K μ ν (x.cast D'.size_eq_N0.symm)) μ x) +
          (D0 (PairConcrete.aC D'.toSeqDom) ((U.extend 1).toConfig.cast D'.size_eq_N0)
              (fun x ↦ (F.restrictCells W).ψ (x.cast D'.size_eq_N0.symm)) μ x -
            D0 (PairConcrete.aC D'.toSeqDom) (q.toConfig.cast D'.size_eq_N0)
              (fun x ↦ (F.restrictCells W).ψ (x.cast D'.size_eq_N0.symm)) μ x)
      else 0 := by
  obtain ⟨y, rfl⟩ := Site.cast_surjective D'.size_eq_N0 x
  have hZ : fineSet D'.toSeqDom (S.toTorus Z) =
      Site.cast D'.size_eq_N0 '' (Z : Set (Site S.size)) := D'.ef_preimage_toTorus Z
  rw [Form1.cast_apply_cast]
  by_cases hI : IsInteriorBond D'.toSeqDom (fineSet D'.toSeqDom X') μ (y.cast D'.size_eq_N0)
  · have hb : (μ, y) ∈ innerBondsIn X₀ := (isInteriorBond_fineSet_cast_iff hX).1 hI
    rw [ite_eq_left hI, aC_eq_spacing D', Form1.cast_apply_cast, Ds2_comp_cast, Ds2_comp_cast,
      D0_comp_cast, D0_comp_cast]
    exact h.frame_p_eq (innerBondsIn_mono hXZ hb) (innerBondsIn_mono hXW hb)
  · rw [ite_eq_right hI]
    exact SecondEntryForms.withConfig_p_of_notMem (F := F.restrictCells W)
      (a := (S.spacing 0 : ℂ)) (U := q.toConfig) (X := Z) (J := fun b ↦ q.toForm b.1.1 b.1.2)
      (b := (μ, y)) fun hb ↦ hI (hx ((isInteriorBond_fineSet_cast_iff hZ).2 hb))

end Torus

end IsRegularArgument

end DomainSeq

/-! ### The numbers of the lemma -/

/-- **The numbers `c'₅`, `B'₂` and `M₁ = L^{m₁}` of `lem:argument-admissible`** (Core
`prop:landau-variants`); they depend on `L` and `G` only. -/
structure ArgumentNumbers where
  /-- The number `c'₅`. -/
  c₅ : ℝ
  /-- The number `B'₂`. -/
  B₂ : ℝ
  /-- The exponent of the block size `M₁ = L^{m₁}` of the background. -/
  m₁ : ℕ
  /-- `c'₅ > 0`. -/
  c₅_pos : 0 < c₅
  /-- `B'₂ ≥ 0`. -/
  B₂_nonneg : 0 ≤ B₂

namespace ArgumentNumbers

open RetainedSmallField Lattices.SeqDom

variable (K : ArgumentNumbers)

/-- **The side `M_⋆ = (2R_W + 20)LM_w + 2M₁`** of the boxes (Core `lem:argument-admissible`), for
walks of the radius `R_W` with the block size `M_w = L^w`. -/
def boxSide (L RW w : ℕ) : ℝ := (2 * RW + 20) * L * (L : ℝ) ^ w + 2 * (L : ℝ) ^ K.m₁

/-- **The smallness of an argument** (Core `eq:argument-admissible-step`), for the numbers
`t`, `α`, `γ₀` of `DomainSeq.IsRegularArgument`, the radius `c_Γ` of the configurations and the
size `γ` of the second entries of the local domains.  The regular fields have the constant `t` in
the units of the layers, and `L³t` in the units `a(x)`. -/
structure IsSmall (L RW w : ℕ) (cΓ γ t α γ₀ : ℝ) : Prop where
  /-- `M_⋆ L³ t ≤ c'₅`. -/
  mul_le : K.boxSide L RW w * ((L : ℝ) ^ 3 * t) ≤ K.c₅
  /-- `2L²B'₂M_⋆L³t + 2L²α < c_Γ`. -/
  add_lt : 2 * (L : ℝ) ^ 2 * K.B₂ * K.boxSide L RW w * ((L : ℝ) ^ 3 * t) +
    (L : ℝ) ^ 2 * (2 * α) < cΓ
  /-- `16L³γ₀ < γ`. -/
  size_lt : 16 * (L : ℝ) ^ 3 * γ₀ < γ

/-- **The geometric hypotheses of `lem:argument-admissible`(ii)** for a sequence `D` of domains
with the block size `L^e`, the order `n`, and walks of the radius `R_W` with the block size
`L^w`. -/
structure IsWalkFor {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)
    (n RW w : ℕ) : Prop where
  /-- The block size of the walks is at most that of the sequence. -/
  w_le : w ≤ e
  /-- The order is at most the last one. -/
  le_k : n ≤ S.k
  /-- The last domain is `Ω_n`. -/
  Ω_succ : D.Ω (n + 1) = ∅
  /-- The torus is large. -/
  torus : 10 * S.L ^ e < S.L ^ S.mT
  /-- The walks fit in the cubes of the sequence. -/
  walk_le : (20 + 2 * RW) * S.L * S.L ^ w ≤ S.L ^ e
  /-- The block size of the walks is above the cutoff of the background. -/
  cutoff_le : 6 * S.L * (21 * S.L) * S.L ^ K.m₁ ≤ S.L ^ w

variable {G : GaugeGroup N}

/-- **The statement of `lem:argument-admissible`(ii) on cubes** (Core), for the scale factor `L`, as
a condition on the numbers `K`.  `ArgumentNumbers.exists_supplies` states that there are such
numbers.

* **The first sequence `D`** has the block size `L^e` and `Ω_{n+1} = ∅`.  Its units `a(x)` are those
  of the argument on `W`, and `Z` is a union of its cubes of side `L^e a_n`.
* **The support `W₀`** contains the cubes of the walks with a margin (`WalkFamilies.IsWalkSupport`).
  The pair is given on `W ⊇ Z^∼ ∩ W₀` only.  The torus is a support of all walks, so `W ⊇ Z^∼` is
  the case without a support.
* **The second sequence `D'`** has `Ω'_i ⊆ Ω_i` and the same block size, as in the Core's (ii).  It
  carries the walks and their local domains, with a Dirichlet domain which is the torus or wide.
* **The conclusion:** if the argument is small (`ArgumentNumbers.IsSmall`), the quadruple
  `(𝐔, K, ψ, p'')` is admissible on `Z` for the local domains `𝔔_{ΓX}` of `lem:unit-second-entry`,
  with the numbers `0 < c'_Γ ≤ c_Γ ≤ c_E ≤ c_□ ≤ 1/48` and `γ`.  These are contained in the domains
  `𝔔_X`.  Moreover `q_z` (`DomainSeq.argumentQuadMix`) is admissible for every `z ∈ ℂ` for which the
  smallness holds with `(1 + |z|)α` and `(1 + |z|)γ₀` in the place of `α` and `γ₀`, which is
  `eq:argument-admissible-family`.

The order `n` satisfies `n ≤ k` (`ArgumentNumbers.IsWalkFor`).  Part (i) of the lemma, for the
domains of `cor:landau-block-inverse` and the sets `Y(σ)`, is not stated here. -/
def Supplies [NeZero N] (hG : G.LieInput) (L : ℕ) : Prop :=
  ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R R' : ℕ} [NeZero R'] (D : DomainSeq S e he R)
    (D' : DomainSeq S e he R') {n RW w RX : ℕ},
    D.Ω (n + 1) = ∅ → (∀ i, D'.Ω i ⊆ D.Ω i) → ∀ (hS : K.IsWalkFor D' n RW w), S.L = L →
  ∀ (hM : 12 ≤ (D'.reblock w hS.w_le).toSeqDom.L ^ (D'.reblock w hS.w_le).toSeqDom.mM)
    (hR : 12 * (D'.reblock w hS.w_le).toSeqDom.L ≤ (D'.reblock w hS.w_le).toSeqDom.R)
    {ΩD : Set (Tor (Lattices.ellT (D'.reblock w hS.w_le).toSeqDom.L
      (D'.reblock w hS.w_le).toSeqDom.mT))}
    (hD : GridDirichlet (D'.reblock w hS.w_le).toSeqDom hM hR ΩD),
    (D'.reblock w hS.w_le).toSeqDom.IsWide ΩD → ∀
    {ccube cE cΓ cΓ' γ β βd t α γ₀ : ℝ}, 0 < cΓ' → cΓ' ≤ cΓ → cΓ ≤ cE → cE ≤ ccube →
    ccube ≤ 1 / 48 → 0 < γ → 0 < β → β ≤ βd → βd < 1 → 0 ≤ t → 0 ≤ γ₀ →
    K.IsSmall S.L RW w cΓ' γ t α γ₀ →
  ∀ (hen : e + n ≤ S.mT + S.k) {Z W W₀ : Finset (Site S.size)},
    (S.grid (e + n) hen).IsUnion Z →
    IsWalkSupport D'.toSeqDom n w RW ΩD {x | x.cast D'.size_eq_N0.symm ∈ W₀} →
    (S.grid (e + n) hen).enlargeSites 1 Z ∩ W₀ ⊆ W →
  ∀ {q : PairOn N W} {U : SupportField G W} {A' : Form1 N S.size} {F : SecondEntryForms N S.size},
    D.IsRegularArgument hG n βd t α γ₀ Z q U A' F →
    WalkFamilies.Admissible hD RW
        (QGamXT (hM := hM) (hR := hR) G ccube cE RX cΓ RW n cΓ' γ β)
        {x | x.cast D'.size_eq_N0.symm ∈ Z}
        ((q.frame (S.spacing 0) F Z).toQuad (D'.reblock w hS.w_le)) ∧
      ∀ z : ℂ, K.IsSmall S.L RW w cΓ' γ t ((1 + ‖z‖) * α) ((1 + ‖z‖) * γ₀) →
        WalkFamilies.Admissible hD RW
          (QGamXT (hM := hM) (hR := hR) G ccube cE RX cΓ RW n cΓ' γ β)
          {x | x.cast D'.size_eq_N0.symm ∈ Z}
          ((D'.reblock w hS.w_le).argumentQuadMix q U A' F Z z)

/-- **`lem:argument-admissible`(ii) on cubes** (Core): for every compact connected `G` with the
properties `GaugeGroup.LieInput` and every odd `L ≥ 28` there are numbers `c'₅ > 0`, `B'₂` and
`M₁ = L^{m₁}` with which the quadruple `(𝐔, K, ψ, p'')` of a small argument over a regular gauge
field, and the quadruples `q_z` of its family, are admissible on cubes
(`ArgumentNumbers.Supplies`).

The proof applies upstream's `WalkFamilies.argument_admissible_ii_T`, which is the lemma on sequences
of domains of the torus, to the second sequence `D'`: its units are at most those of `D`, so the
argument has the sizes `L³t`, `2α`, `γ₀` in them (`DomainSeq.IsRegularArgument.torus_plaq_le` and the
following statements).  Since `Ω'_j = ∅` for `j > n`, the walks of the old sequence of the order `n`
are those of `D'` (`WalkFamilies.admissible_QGamXT_of_oldSeq`).  The remainder `p''` of the frame is
upstream's on the enlargements of the cubes of the walks, which lie in the support with a margin. -/
theorem exists_supplies [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hG : G.LieInput) {L : ℕ} (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ K : ArgumentNumbers, K.Supplies hG L := by
  have hL3 : 3 ≤ L := by omega
  obtain ⟨c₅, B₂, m₁, hc₅, hB₂, H⟩ := argument_admissible_ii_T G hG G.isClosed_mats
    G.isConnected_carrier (refSeqDom L hodd hL3) hL
  refine ⟨⟨c₅, B₂, m₁, hc₅, hB₂⟩, ?_⟩
  intro S e he R R' _ D D' n RW w RX hDn hΩ hS hSL hM hR ΩD hD hwide ccube cE cΓ cΓ' γ β βd t α γ₀
    h₁ h₂ h₃ h₄ h₅ hγ hβ hββ hβd ht hγ₀ hsm hen Z W W₀ hZ hW₀ hZW q U A' F h
  haveI : Fact (D'.toSeqDom.IsWide ΩD) := ⟨hwide⟩
  -- there is no domain above the order `n`
  have hempty : ∀ j, n < j → D'.toSeqDom.Ω j = ∅ := fun j hj ↦ by
    have h₀ : D'.Ω j = ∅ := subset_empty.1 ((D'.Ω_anti (Nat.succ_le_of_lt hj)).trans hS.Ω_succ.le)
    change S.toTorus (D'.Ω j) = ∅
    rw [h₀, Scales.toTorus_empty]
  have hk : ∀ x, D'.toDomSeq.sc x ≤ S.k := fun x ↦
    (D'.sc_le_of_notMem (i := n) (by simp [hS.Ω_succ])).trans hS.le_k
  -- the sets on the torus
  have hZT : fineSet D'.toSeqDom (S.toTorus Z) =
      Site.cast D'.size_eq_N0 '' (Z : Set (Site S.size)) := D'.ef_preimage_toTorus Z
  obtain ⟨Q, hQ⟩ := CubeGrid.isUnion_iff_exists.1 hZ
  have hcub : IsCubeUnion D'.toSeqDom
      (gridSide D'.toSeqDom (D'.toSeqDom.L ^ D'.toSeqDom.mM) n) (S.toTorus Z) := by
    rw [← hQ]
    exact D'.isCubeUnion_gridSide_toTorus_unionSites hen Q
  have hZT' : fineSet D'.toSeqDom (tilde D'.toSeqDom
      (gridSide D'.toSeqDom (D'.toSeqDom.L ^ D'.toSeqDom.mM) n) (S.toTorus Z)) =
      Site.cast D'.size_eq_N0 '' ((S.grid (e + n) hen).enlargeSites 1 Z : Set (Site S.size)) := by
    have hside : gridSide D'.toSeqDom (D'.toSeqDom.L ^ D'.toSeqDom.mM) n =
        Lattices.sp S.L S.k (e + n) := D'.gridSide_toSeqDom_pow e n
    rw [hside, ← hQ, CubeGrid.enlargeSites_unionSites, Cubes.enlargeIter_one]
    exact D'.fineSet_tilde_toTorus hen Q
  have hX := DomainSeq.IsRegularArgument.fineSet_inter_latSupport D'.size_eq_N0 (W₀ := W₀) hZT
  have hX' := DomainSeq.IsRegularArgument.fineSet_inter_latSupport D'.size_eq_N0 (W₀ := W₀) hZT'
  have hZ₁ : Z ⊆ (S.grid (e + n) hen).enlargeSites 1 Z :=
    (S.grid (e + n) hen).subset_enlargeSites 1 Z
  have hXW : Z ∩ W₀ ⊆ W := (inter_subset_inter_right hZ₁).trans hZW
  have hmem : ∀ (V : Finset (Site S.size)) (y : Site S.size), y.cast D'.size_eq_N0 ∈
      {x : Site (SequenceAverages.N0 D'.toSeqDom) | x.cast D'.size_eq_N0.symm ∈ V} → y ∈ V := by
    intro V y hy
    have hy' : (y.cast D'.size_eq_N0).cast D'.size_eq_N0.symm ∈ V := hy
    rwa [Site.cast_symm_cast] at hy'
  have hYZ : fineSet D'.toSeqDom (S.toTorus Z) = {x : Site (SequenceAverages.N0 D'.toSeqDom) | x.cast D'.size_eq_N0.symm ∈ Z} := by
    rw [hZT]
    ext x
    rw [Site.mem_image_cast]
    exact Iff.rfl
  -- the configuration of the pair
  have hUb : AverageHolo.moveC ((U.extend 1).toConfig.cast D'.size_eq_N0)
      (PairConcrete.aC D'.toSeqDom • Form1.cast D'.size_eq_N0 (Form1.restrictOn (· ∈ W) A')) =
        q.toConfig.cast D'.size_eq_N0 := by
    rw [DomainSeq.IsRegularArgument.aC_eq_spacing D']
    exact PairOn.moveC_cast_eq D'.size_eq_N0 h.eq
  -- the statement on the old sequence
  have main : ∀ (hmw' : w ≤ (RetainedUnit.oldSeq D'.toSeqDom n).mM)
      (hC : WalkLocal.RetainedBaseCells (RetainedUnit.oldSeq D'.toSeqDom n) w)
      (hM' : 12 ≤ (walkSeq D'.toSeqDom n w hmw' hC).L ^ (walkSeq D'.toSeqDom n w hmw' hC).mM)
      (hR' : 12 * (walkSeq D'.toSeqDom n w hmw' hC).L ≤ (walkSeq D'.toSeqDom n w hmw' hC).R)
      (hD' : GridDirichlet (walkSeq D'.toSeqDom n w hmw' hC) hM' hR' ΩD),
      WalkFamilies.Admissible hD' RW (QGamXT (S := walkSeq D'.toSeqDom n w hmw' hC) (hM := hM') (hR := hR')
        (N := N) G ccube cE RX cΓ RW n cΓ' γ β) {x : Site (SequenceAverages.N0 D'.toSeqDom) | x.cast D'.size_eq_N0.symm ∈ Z}
        ⟨q.toConfig.cast D'.size_eq_N0,
          fun μ ν x ↦ (F.restrictCells W).K μ ν (x.cast D'.size_eq_N0.symm),
          fun x ↦ (F.restrictCells W).ψ (x.cast D'.size_eq_N0.symm),
          Form1.cast D'.size_eq_N0 (q.frame (S.spacing 0) F Z).p⟩ ∧
      ∀ z : ℂ, (⟨c₅, B₂, m₁, hc₅, hB₂⟩ : ArgumentNumbers).IsSmall S.L RW w cΓ' γ t
          ((1 + ‖z‖) * α) ((1 + ‖z‖) * γ₀) →
        WalkFamilies.Admissible hD' RW (QGamXT (S := walkSeq D'.toSeqDom n w hmw' hC) (hM := hM') (hR := hR')
          (N := N) G ccube cE RX cΓ RW n cΓ' γ β) {x : Site (SequenceAverages.N0 D'.toSeqDom) | x.cast D'.size_eq_N0.symm ∈ Z}
          (Quad.mix (S := walkSeq D'.toSeqDom n w hmw' hC)
            ((U.extend 1).toConfig.cast D'.size_eq_N0)
            (Form1.cast D'.size_eq_N0 (Form1.restrictOn (· ∈ W) A'))
            (fun μ ν x ↦ (F.restrictCells W).K μ ν (x.cast D'.size_eq_N0.symm))
            (fun x ↦ (F.restrictCells W).ψ (x.cast D'.size_eq_N0.symm))
            (Form1.cast D'.size_eq_N0 (q.frame (S.spacing 0) F Z).p) z) := by
    intro hmw' hC hM' hR' hD'
    by_cases hα : 0 ≤ α
    swap
    · -- without a cube of the walks in `Z` nothing is claimed
      have hno : ∀ q' r, (toDomainsDirichlet _ hM' hR' hD').InD q' → r ≤ RW →
          ¬ enl q' (r + 9) ⊆ {x : Site (SequenceAverages.N0 D'.toSeqDom) | x.cast D'.size_eq_N0.symm ∈ Z} := by
        intro q' r hq hr hsub
        obtain ⟨x, hx₀, hx₁, -, -⟩ := enl9_plaq hD' hS.le_k hS.walk_le hq
        replace hx₀ := enl_mono q' (Nat.le_add_left 9 r) hx₀
        replace hx₁ := enl_mono q' (Nat.le_add_left 9 r) hx₁
        obtain ⟨y, rfl⟩ := Site.cast_surjective D'.size_eq_N0 x
        have k₀ : y ∈ Z := hmem Z y (hsub hx₀)
        have k₁ : y ∈ W₀ := hmem W₀ y (hW₀.enl_subset hq hr hx₀)
        have k₂ : y + unit S.size 0 ∈ Z := hmem Z (y + unit S.size 0) (by
          rw [Site.cast_add_unit D'.size_eq_N0]
          exact hsub hx₁)
        have k₃ : y + unit S.size 0 ∈ W₀ := hmem W₀ (y + unit S.size 0) (by
          rw [Site.cast_add_unit D'.size_eq_N0]
          exact hW₀.enl_subset hq hr hx₁)
        exact hα ((mul_nonneg (D.spacingAt_pos y).le (norm_nonneg _)).trans (h.form_le y k₀ 0
          (mem_bondsIn.2 ⟨hXW (mem_inter.2 ⟨k₀, k₁⟩), hXW (mem_inter.2 ⟨k₂, k₃⟩)⟩)))
      exact ⟨fun q' r hq hr hsub ↦ (hno q' r hq hr hsub).elim,
        fun _ _ q' r hq hr hsub ↦ (hno q' r hq hr hsub).elim⟩
    obtain ⟨k₁, k₂⟩ := H D'.toSeqDom n hSL hS.le_k (hempty (n + 2) (by omega)) hS.torus w RW hmw'
      hS.walk_le hS.cutoff_le hC hM' hR' hD' ccube cE cΓ cΓ' γ β βd RX h₁ h₂ h₃ h₄ h₅ hγ hβ hββ hβd
      (S.toTorus Z) hcub {x : Site (SequenceAverages.N0 D'.toSeqDom) | x.cast D'.size_eq_N0.symm ∈ W₀} hW₀
      ((U.extend 1).toConfig.cast D'.size_eq_N0)
      (Form1.cast D'.size_eq_N0 (Form1.restrictOn (· ∈ W) A'))
      (fun μ ν x ↦ (F.restrictCells W).K μ ν (x.cast D'.size_eq_N0.symm))
      (fun x ↦ (F.restrictCells W).ψ (x.cast D'.size_eq_N0.symm))
      (Form1.cast D'.size_eq_N0 F.p) ((S.L : ℝ) ^ 3 * t) (2 * α) γ₀
      (fun μ x ↦ by
        obtain ⟨y, rfl⟩ := Site.cast_surjective D'.size_eq_N0 x
        rw [Config.cast_apply_cast]
        exact ((U.extend 1) μ y).2)
      (fun μ x ↦ by
        obtain ⟨y, rfl⟩ := Site.cast_surjective D'.size_eq_N0 x
        rw [Form1.cast_apply_cast]
        by_cases hb : (μ, y) ∈ bondsIn W
        · rw [Form1.restrictOn_apply_of_mem _ (mem_bondsIn.1 hb)]
          exact h.form_mem (μ, y) hb
        · rw [Form1.restrictOn_apply_of_notMem _ fun hb' ↦ hb (mem_bondsIn.2 hb')]
          exact (G.lieCSubmodule hG).zero_mem)
      (fun μ ν x ↦ h.forms.restrictCells_K_antisymm ν μ _)
      (h.torus_plaq_le hΩ ht hk hX' hZW) (h.torus_current_le hΩ hk hX' hZW)
      (h.torus_formBoundOn hΩ hα hX hXW inter_subset_left)
      (h.torus_localSizeAt hΩ hDn hγ₀ (hβ.le.trans hββ) hX hXW)
      hsm.mul_le hsm.add_lt hsm.size_lt
    rw [hYZ] at k₁ k₂
    -- the remainder on the enlargements of the cubes of the walks
    have hp : ∀ q' r, (toDomainsDirichlet _ hM' hR' hD').InD q' → r ≤ RW →
        ∀ μ x, x ∈ enl q' (r + 9) → x + unit _ μ ∈ enl q' (r + 9) →
        (IsInteriorBond D'.toSeqDom (fineSet D'.toSeqDom (S.toTorus Z)) μ x →
          IsInteriorBond D'.toSeqDom (fineSet D'.toSeqDom (S.toTorus Z ∩
            latSupport D'.toSeqDom {x : Site (SequenceAverages.N0 D'.toSeqDom) | x.cast D'.size_eq_N0.symm ∈ W₀})) μ x) :=
      fun q' r hq hr μ x hx hx' hI ↦ interior_inter_latSupport hI
        (fun z hz ↦ hW₀.near_enl hq hr hx z hz) (fun z hz ↦ hW₀.near_enl hq hr hx' z hz)
    refine ⟨admissible_QGamXT_eqOn_cubes G k₁ fun q' r hq hr hsub ↦ ⟨fun _ _ ↦ rfl,
      fun μ x hx hx' ↦ ⟨(congrFun (congrFun hUb μ) x).symm, ?_⟩, fun _ _ _ _ _ _ _ ↦ rfl⟩,
      fun z hz ↦ admissible_QGamXT_eqOn_cubes G (k₂ z ?_ ?_) fun q' r hq hr hsub ↦
        ⟨fun _ _ ↦ rfl, fun μ x hx hx' ↦ ⟨rfl, congrArg (mixMat z) ?_⟩,
          fun _ _ _ _ _ _ _ ↦ rfl⟩⟩
    · have := h.torus_frame_p_eq hX hXW inter_subset_left (hp q' r hq hr μ x hx hx')
      rw [← hUb] at this
      exact this
    · refine lt_of_eq_of_lt ?_ hz.add_lt
      have e₁ : (S.L : ℝ) ^ 2 * (1 + ‖z‖) * (2 * α) = (S.L : ℝ) ^ 2 * (2 * ((1 + ‖z‖) * α)) := by
        ring
      exact congrArg (fun y : ℝ ↦ 2 * (S.L : ℝ) ^ 2 * B₂ *
        (⟨c₅, B₂, m₁, hc₅, hB₂⟩ : ArgumentNumbers).boxSide S.L RW w * ((S.L : ℝ) ^ 3 * t) + y) e₁
    · refine lt_of_eq_of_lt ?_ hz.size_lt
      change 16 * (S.L : ℝ) ^ 3 * (1 + ‖z‖) * γ₀ = 16 * (S.L : ℝ) ^ 3 * ((1 + ‖z‖) * γ₀)
      ring
    · have := h.torus_frame_p_eq hX hXW inter_subset_left (hp q' r hq hr μ x hx hx')
      rw [← hUb] at this
      exact this
  exact ⟨admissible_QGamXT_of_oldSeq (S := D'.toSeqDom) hS.w_le hempty G hD
      fun hmw' hC hM' hR' hD' ↦ (main hmw' hC hM' hR' hD').1,
    fun z hz ↦ admissible_QGamXT_of_oldSeq (S := D'.toSeqDom) hS.w_le hempty G hD
      fun hmw' hC hM' hR' hD' ↦ (main hmw' hC hM' hR' hD').2 z hz⟩

/-- **The smallness holds for small arguments**: after the block size of the walks and the radii
`c_Γ`, `γ` of the local domains are fixed, it holds for all `t`, `α`, `γ₀` up to a positive
number. -/
theorem exists_isSmall {L : ℕ} (hL : 0 < L) (RW w : ℕ) {cΓ γ : ℝ} (hcΓ : 0 < cΓ) (hγ : 0 < γ) :
    ∃ c > (0 : ℝ), ∀ t α γ₀ : ℝ, t ≤ c → α ≤ c → γ₀ ≤ c → K.IsSmall L RW w cΓ γ t α γ₀ := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hM : 0 < K.boxSide L RW w := by unfold boxSide; positivity
  have hB := K.B₂_nonneg
  have hc₅ := K.c₅_pos
  set a := K.boxSide L RW w * (L : ℝ) ^ 3 with ha
  set b := 2 * (L : ℝ) ^ 2 * K.B₂ * K.boxSide L RW w * (L : ℝ) ^ 3 + (L : ℝ) ^ 2 * 2 with hb
  have ha₀ : 0 < a := by positivity
  have hb₀ : 0 < b := by positivity
  refine ⟨min (K.c₅ / a) (min (cΓ / (2 * b)) (γ / (32 * (L : ℝ) ^ 3))), by positivity, ?_⟩
  intro t α γ₀ ht hα hγ₀
  simp only [le_min_iff] at ht hα hγ₀
  have h₁ := (le_div_iff₀' ha₀).1 ht.1
  have h₂ := (le_div_iff₀' (by positivity)).1 ht.2.1
  have h₃ := (le_div_iff₀' (by positivity)).1 hα.2.1
  have h₄ := (le_div_iff₀' (by positivity)).1 hγ₀.2.2
  refine ⟨by linarith [ha ▸ h₁], ?_, by linarith⟩
  have h₅ : 0 ≤ 2 * (L : ℝ) ^ 2 * K.B₂ * K.boxSide L RW w * (L : ℝ) ^ 3 := by positivity
  have h₆ := mul_le_mul_of_nonneg_left ht.2.1 h₅
  have h₇ := mul_le_mul_of_nonneg_left hα.2.1 (show 0 ≤ (L : ℝ) ^ 2 * 2 by positivity)
  have h₈ : b * (cΓ / (2 * b)) = cΓ / 2 := by field_simp
  have h₉ : 2 * (L : ℝ) ^ 2 * K.B₂ * K.boxSide L RW w * (L : ℝ) ^ 3 * (cΓ / (2 * b)) +
      (L : ℝ) ^ 2 * 2 * (cΓ / (2 * b)) = cΓ / 2 := by rw [← add_mul, ← hb, h₈]
  linarith

/-- **The walks of a block size of `def:block-size` fit** (Core `def:parameter-operators`(i),
`def:block-size`): for a sequence with `Ω_{n+1} = ∅` on a large torus, whose block size `L^e` is
one of `def:block-size` for the walk numbers `W`, if the block size `L^w` of the walks has
`w ≥ m₁ + 4`. -/
theorem isWalkFor {L : ℕ} (W : LocalisationWalkConstants L) {S : Scales} {e : ℕ} {he : e ≤ S.mT}
    {R : ℕ} {D : DomainSeq S e he R} {n eMc : ℕ} {κ : ℝ} (hL : S.L = L) (hw : K.m₁ + 4 ≤ W.w)
    (hb : (W.data eMc).IsBlockSize κ (L ^ e)) (hn : n ≤ S.k) (hΩ : D.Ω (n + 1) = ∅)
    (hT : 10 * S.L ^ e < S.L ^ S.mT) : K.IsWalkFor D n (200 * L) W.w := by
  subst hL
  have h := W.walkBlock_mul_le hb
  have hL := W.hL
  refine ⟨(W.w_le_sub_one_of_walkBlock_mul_le h).trans (Nat.sub_le _ _), hn, hΩ, hT,
    le_trans ?_ ((Nat.le_mul_of_pos_right _ S.L_pos).trans h), ?_⟩
  · rw [LocalisationWalkConstants.walkBlock]
    exact Nat.mul_le_mul_right _ (le_max_left _ _)
  · calc 6 * S.L * (21 * S.L) * S.L ^ K.m₁ = 126 * (S.L ^ 2 * S.L ^ K.m₁) := by ring
      _ ≤ S.L ^ 2 * (S.L ^ 2 * S.L ^ K.m₁) := Nat.mul_le_mul_right _ (by nlinarith)
      _ = S.L ^ (K.m₁ + 4) := by ring
      _ ≤ S.L ^ W.w := Nat.pow_le_pow_right S.L_pos hw

/-- **The numbers and the walks of families `E` admit arguments of the sizes `t`, `α`, `γ₀`** (Core
`lem:argument-admissible`(ii), its numerical hypotheses): the walks fit in the cubes of `D`, the
radii of the local domains of `E` are positive, their Hölder exponent is at most that of the forms,
and the numbers of the argument are small, with `c_Γ = min(c_E, 1/48)`. -/
structure AdmitsArguments [NeZero N] {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
    (D : DomainSeq S e he R) {hG : G.LieInput} {w m n : ℕ} {hw : w ≤ e} {κ : ℝ}
    (E : ParameterFamilies (D.reblock w hw).toSeqDom hG m n κ) (βd t α γ₀ : ℝ) : Prop where
  /-- The walks fit. -/
  isWalkFor : K.IsWalkFor D n E.RW w
  /-- `c_E > 0`. -/
  cE_pos : 0 < E.cE
  /-- `c_E ≤ c_□`. -/
  cE_le : E.cE ≤ E.ccube
  /-- `γ > 0`. -/
  γ_pos : 0 < E.γ
  /-- `β > 0`. -/
  β_pos : 0 < E.β
  /-- `β ≤ β_d`. -/
  β_le : E.β ≤ βd
  /-- `β_d < 1`. -/
  βd_lt_one : βd < 1
  /-- `t ≥ 0`. -/
  t_nonneg : 0 ≤ t
  /-- `γ₀ ≥ 0`. -/
  γ₀_nonneg : 0 ≤ γ₀
  /-- The argument is small. -/
  isSmall : K.IsSmall S.L E.RW w (min E.cE (1 / 48)) E.γ t α γ₀

/-- **The families of the localisation field admit small arguments** (Core
`def:parameter-operators`(i), `prop:parameter-field`): the numbers are those of
`LocalisationWalkConstants.IsSupplied`. -/
theorem admitsArguments_of_isSupplied [NeZero N] {L : ℕ} {W : LocalisationWalkConstants L}
    {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
    {hG : G.LieInput} {w m n : ℕ} {hw : w ≤ e} {κ γ : ℝ}
    {E : ParameterFamilies (D.reblock w hw).toSeqDom hG m n κ} (hE : W.IsSupplied γ E)
    (hS : K.IsWalkFor D n (200 * L) w) (hγ : 0 < γ) {βd t α γ₀ : ℝ} (hβd : 1 / 2 ≤ βd)
    (hβ₁ : βd < 1) (ht : 0 ≤ t) (hγ₀ : 0 ≤ γ₀)
    (hsm : K.IsSmall S.L (200 * L) w (min W.cE (1 / 48)) γ t α γ₀) :
    K.AdmitsArguments D E βd t α γ₀ where
  isWalkFor := hE.RW_eq ▸ hS
  cE_pos := hE.cE_eq ▸ W.cE_pos
  cE_le := by rw [hE.cE_eq, hE.ccube_eq]; exact W.cE_le
  γ_pos := hE.γ_eq ▸ hγ
  β_pos := by rw [hE.β_eq]; norm_num
  β_le := hE.β_eq ▸ hβd
  βd_lt_one := hβ₁
  t_nonneg := ht
  γ₀_nonneg := hγ₀
  isSmall := by rwa [hE.RW_eq, hE.cE_eq, hE.γ_eq]

variable {K} in
/-- **The frame of a small argument is admissible for the local domains of given families** (Core
`lem:argument-admissible`(ii)), on a union `Z` of cubes of the side `L^e a_n` of the sequence with
`Z^∼ ⊆ W`: the lemma for one sequence and the radii `c'_Γ = c_Γ = c_E = c_□ = min(c_E, 1/48)`, whose
local domains are contained in those of the families. -/
theorem Supplies.admissible_frame [NeZero N] {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
    {D : DomainSeq S e he R} {hG : G.LieInput} (hK : K.Supplies hG S.L) {w m n : ℕ} {hw : w ≤ e}
    {κ : ℝ} {E : ParameterFamilies (D.reblock w hw).toSeqDom hG m n κ} {βd t α γ₀ : ℝ}
    (hE : K.AdmitsArguments D E βd t α γ₀) (hen : e + n ≤ S.mT + S.k) {Z W : Finset (Site S.size)}
    (hZ : (S.grid (e + n) hen).IsUnion Z) (hZW : (S.grid (e + n) hen).enlargeSites 1 Z ⊆ W)
    {q : PairOn N W} {U : SupportField G W} {A' : Form1 N S.size} {F : SecondEntryForms N S.size}
    (h : D.IsRegularArgument hG n βd t α γ₀ Z q U A' F) :
    WalkFamilies.Admissible E.hD E.RW
      (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ E.β)
      {x | x.cast D.size_eq_N0.symm ∈ Z} ((q.frame (S.spacing 0) F Z).toQuad (D.reblock w hw)) :=
  have hc := min_le_left E.cE (1 / 48)
  admissible_mono_dom (hc.trans hE.cE_le) hc (RetainedUnit.admissible_QXT_of_QGamXT G le_rfl le_rfl
    (hK D D hE.isWalkFor.Ω_succ (fun _ ↦ subset_rfl) hE.isWalkFor rfl E.hM E.hR E.hD E.isWide
      (lt_min hE.cE_pos (by norm_num)) le_rfl le_rfl le_rfl (min_le_right _ _) hE.γ_pos hE.β_pos
        hE.β_le hE.βd_lt_one hE.t_nonneg hE.γ₀_nonneg hE.isSmall hen (W₀ := univ) hZ
        (by simpa only [mem_univ, Set.ofPred_true] using
          isWalkSupport_univ D.toSeqDom n w E.RW E.ΩD) (inter_subset_left.trans hZW) h).1)

variable {K} in
/-- **The conditions of `prop:parameter-field` at a regular argument** (Core
`prop:membership-operation`, the first field; `lem:argument-admissible`(ii)): for a sequence with a
block size `L^e ≤ M` and families `E` on it, the frame `(𝐔, K, ψ, p'')` of a small argument on `W`,
over a regular gauge field, satisfies the conditions of a field with parameters on the cubes of `B`
with `B^∼ ⊆ W`, if the centre of the field lies in `B`. -/
theorem Supplies.isCubeFieldDefined [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    {C : CubeSystem} {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R] {D : DomainSeq C.toScales e he R}
    {n w : ℕ} {hn : n ≤ C.k} {hG : G.LieInput} (hK : K.Supplies hG C.L) (heM : e ≤ C.eM)
    {κ : ℝ} {hw : w ≤ e} {E : ParameterFamilies (D.reblock w hw).toSeqDom hG C.eM n κ}
    {βd t α γ₀ : ℝ} (hE : K.AdmitsArguments D E βd t α γ₀) {A₀ B : Finset (C.pi n hn).Idx}
    {s : (C.pi n hn).Idx → ℂ} (hs : CubeSystem.IsCubeParameters κ A₀ B s) (hA₀ : A₀ ⊆ B)
    {W : Finset (Site C.size)} (hBW : (C.pi n hn).unionSites (Cubes.enlargeIter 1 B) ⊆ W)
    {q : PairOn N W} {U : SupportField G W} {A' : Form1 N C.size} {F : SecondEntryForms N C.size}
    (h : D.IsRegularArgument hG n βd t α γ₀ ((C.pi n hn).unionSites B) q U A' F) :
    (D.reblock w hw).IsCubeFieldDefined E A₀ s
      (q.frame (C.spacing 0) F ((C.pi n hn).unionSites B)) B where
  parameters := hs
  K_mem := h.forms.restrictCells_K_mem hG
  ψ_mem := h.forms.restrictCells_ψ_mem hG
  p_mem := h.frame_p_mem _
  skew := h.forms.restrictCells_K_antisymm
  adm := by
    have hdvd : (C.grid (e + n) (CubeSystem.le_of_le_k hn heM)).side ∣ (C.pi n hn).side :=
      pow_dvd_pow C.L (Nat.add_le_add_right heM n)
    refine GridMaps.admissible_mono (hK.admissible_frame hE _
      ((CubeGrid.isUnion_unionSites B).of_dvd hdvd) ?_ h) ?_
    · refine (CubeGrid.enlargeSites_subset_of_dvd hdvd le_rfl _).trans ?_
      rwa [CubeGrid.enlargeSites_unionSites]
    · intro x hx
      exact CubeGrid.unionSites_mono (hs.fieldCubes_subset.trans (union_subset hA₀ subset_rfl)) hx

end ArgumentNumbers

end CoreLean.WilsonLoop
