module

public import CoreLean.GridBIW2
public import CoreLean.LAStepFamilies
public import CoreLean.LAVIe
public import CoreLean.WilsonLoop.Core.EnlargeSitesDistance
public import CoreLean.WilsonLoop.Core.LabelDataOrdersAction
public import CoreLean.WilsonLoop.Core.LayerPairSpace
public import CoreLean.WilsonLoop.Core.LocalisationFamilies
public import CoreLean.WilsonLoop.Core.PairQuadAdmissible
public import CoreLean.WilsonLoop.Core.PairSpaceBridge
public import CoreLean.WilsonLoop.Core.ParameterFieldOnCubes
public import CoreLean.WilsonLoop.Core.StageCellGauge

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
* `ArgumentNumbers.exists_supplies`: `lem:argument-admissible`(ii) on cubes.  It is reserved for
  upstream and its proof is `sorry`.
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
  `prop:membership-operation`, where the Core uses the lemma.  Upstream's
  `argument_admissible_ii_T` has `n + 1 ≤ k`, so its transfer leaves the last order `n = k` open.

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
`q = (𝐔, 𝐉)` on `W ⊇ Z^∼` over a gauge field `U` on `W`, with a form `A'` and the forms
`F = (K, ψ, p)`, for a sequence with `Ω_{n+1} = ∅` and in its units `a(x)`:

* `U` satisfies `eq:argument-regular` with the constant `t`;
* `𝐔 = e^{ia₀A'}U` on the bonds of `W`, with `a(x)‖A'(x)‖ ≤ α` and `a(x)²‖(∇_U A')(x)‖ ≤ α` at the
  sites of `Z`;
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
  /-- The form is small at the sites of `Z`, in the units. -/
  form_le : ∀ x ∈ Z, ∀ μ, D.spacingAt x * ‖A' μ x‖ ≤ α
  /-- The covariant differences of the form are small at the sites of `Z`, in the units. -/
  grad_le : ∀ x ∈ Z, ∀ μ ν,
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
  form_le _ _ _ := by simpa using hα
  grad_le _ _ _ _ := by simpa [Dfw, Ad] using hα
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
      form_le := fun _ _ _ ↦ by simp
      grad_le := fun _ _ _ _ ↦ by simp [Dfw, Ad]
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
`(U, A', F)` on the layers of `D`, if the restriction of `U` is regular on `W`, the plaquettes at
the sites of `Z` lie in `W`, and `α`, `γ₀` bound the forms and the second entries on every layer.
The conditions do not bound the current of `U`, which is a part of the regularity. -/
theorem IsLayerPairRep.isRegularArgument {C : CubeSystem} {G : GaugeGroup N} {hG : G.LieInput}
    {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R] {D : DomainSeq C.toScales e he R} {βd Br : ℝ}
    {n : ℕ} {bd : LayerBounds} {X W Z : Finset (Site C.size)} {q : PairOn N X}
    {U : SupportField G X} {A' : Form1 N C.size} {F : SecondEntryForms N C.size}
    (h : IsLayerPairRep C G βd Br D.Ω n bd q U A' F) (hW : W ⊆ X) (hn : n ≤ C.k)
    (hΩ : D.Ω (n + 1) = ∅) {t α γ₀ : ℝ}
    (hU : SupportField.restrict W (U.extend 1) ∈ regularFields D W hG t)
    (hZ : ∀ x ∈ Z, ∀ μ ν, plaqCorners x μ ν ⊆ W) (hα : ∀ m ≤ n, bd.form m ≤ α)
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
      form_le := fun x hx μ ↦ ?_
      grad_le := fun x hx μ ν ↦ ?_
      J_mem := h'.J_mem
      forms := h'.forms
      size := fun m hm ↦ (h'.size m hm).mono_const (hγ₀ m hm) }
  · obtain ⟨h₁, h₂, -, -⟩ := plaqCorners_subset_iff.1 (hZ x hx μ μ)
    exact (h'.form_le _ (hsc x) (μ, x) (mem_bondsIn.2 ⟨h₁, h₂⟩) (hlayer h₁)).trans
      (hα _ (hsc x))
  · exact (h'.grad_le _ (hsc x) x (hlayer (hZ x hx μ ν (mem_plaqCorners_self ..))) μ ν
      (hZ x hx μ ν)).trans (hα _ (hsc x))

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
  /-- The order is at most the last one.  Upstream's `argument_admissible_ii_T` has `n < k`. -/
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
  of the argument on `W`, and `Z` is a union of its cubes of side `L^e a_n` with `Z^∼ ⊆ W`.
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
  ∀ (hen : e + n ≤ S.mT + S.k) {Z W : Finset (Site S.size)}, (S.grid (e + n) hen).IsUnion Z →
    (S.grid (e + n) hen).enlargeSites 1 Z ⊆ W →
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

The proof is `sorry`: the lemma is reserved for upstream. Upstream's
`WalkFamilies.argument_admissible_ii_T` is the lemma on upstream's sequences of domains and sets
of the torus, for the orders `n + 1 ≤ k` and the same local domains.  What remains is its transfer
to the sequences and the unions of cubes used here, and the last order `n = k`.  Its second
sequence is the old sequence of the first; for any other with smaller domains the units are
smaller, and the conditions on the argument hold in them too.  Both measure the plaquettes in the
Hilbert–Schmidt norm `hs`, so no factor `√N` enters the numbers. -/
theorem exists_supplies [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hG : G.LieInput) {L : ℕ} (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ K : ArgumentNumbers, K.Supplies hG L := by
  sorry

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
        hE.β_le hE.βd_lt_one hE.t_nonneg hE.γ₀_nonneg hE.isSmall hen hZ hZW h).1)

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
