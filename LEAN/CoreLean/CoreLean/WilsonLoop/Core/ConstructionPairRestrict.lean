module

public import CoreLean.WilsonLoop.Core.ConstructionPairs
public import CoreLean.WilsonLoop.Core.DomainSites

/-!
# Restrictions of the pairs of the constructions to the domains of a finer scale

The restriction to a domain `X ⊆ Y` of a finer scale `j ≤ n` of a pair of the sets
`𝔈_{n+1}(Y; ρ)` of Core `def:evaluation-pairs` (`Continuum Limit Drafts/BALABAN_CORE.tex`;
`Core/ConstructionPairs.lean`) is the moved pair over it with the zero field and the zero function,
so it is a pair of the kind (iii) of `𝔈_j(X; ρ)` (of `𝔈_j(X; θρ)`) as soon as it satisfies the
explicit conditions for the scale `j` on `X` with the radii `ρ⁺` (`θρ`): the remark after
`prop:membership-step`, "the pair of this proposition is then a pair of the kind (iii) of
`𝔈_j(X; θρ)` when `(𝐔, 𝐉)` is the restriction of a pair of `𝔈_{n+1}(Y; ρ)`".  This file proves this
structural part for every choice of the classes (`ConstructionClasses`), the restriction keeping
the gauge field of the base and the field of the move; the explicit conditions at the finer scale
are the analytic part, `prop:membership-step` with the zero field, and a hypothesis here.

## Main statements

* `CoreLean.WilsonLoop.IsConstructionPair.restrict_of_le`: the restriction to `X ⊆ Y` of a pair of
  `𝔈_{i+1}(Y; ρ)` with the explicit conditions with the radii `ρ⁺` for the scale `j ≤ i` on `X` is a
  moved pair of `𝔈_j(X; ρ)`, with the restricted gauge field and the same field of the move;
  `restrict_mem_scaledConstructionPairs`: with the radii `θρ`, a pair of `𝔈_j(X; θρ)`.
* `CoreLean.WilsonLoop.restrict_mem_scaledConstructionPairs_of_isUnion`: for a pair on a union `Λ`
  of cubes of `π_m` whose restriction to every domain `Y ⊆ Λ` of `𝐃_m` is a pair of `𝔈_m(Y; ρ)` with
  a formation whose restrictions to the domains of `𝐃_j` in `Y` satisfy the explicit conditions with
  the radii `θρ`, the restriction to every domain `X ⊆ Λ` of `𝐃_j`, `j < m`, is a pair of
  `𝔈_j(X; θρ)`: the geometric step of [WL] `lem:space-inclusion`(ii) for the full sets.
* `CoreLean.WilsonLoop.EvaluationRoots.withConstructionPairs`: the roots of the sets `𝔈°` whose
  roots of the third form are the restrictions of the pairs of the sets `𝔈_{m'}(Y; ρ)`.

## References

* Core `def:evaluation-pairs`, `prop:membership-step` and the remark after it,
  `eq:moved-pair`, the sets `𝔈°` before `prop:deep-membership`; [WL] `def:dressed-loop`(vii),
  `lem:space-inclusion`(ii).
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

variable {C : CubeSystem} {G : GaugeGroup N} [NeZero N] {P : PairSpaceParams N C G}
  {D : ℕ → Set (Finset (Site C.size))} {R : EvaluationRadii} {𝓚 : ConstructionClasses C G}

omit [NeZero N] in
/-- **The restriction is the move by the zero field** (Core `def:evaluation-pairs`(iii),
`eq:moved-pair`): the restriction of a pair is its moved pair with the zero field and the zero
function, whose five numbers of `eq:shift-domain` vanish. -/
theorem PairOn.isMoveBy_zero {X : Finset (Site C.size)} (q : PairOn N X) (hG : G.LieInput)
    (βd : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (i : ℕ) (U : SupportField G X) :
    q.IsMoveBy C hG βd ρ i U q 0 0 :=
  ⟨fun _ _ ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie,
    fun _ ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie, IsShiftOfSize.zero hρ,
    (PairOn.move_zero q).symm⟩

namespace IsConstructionPair

variable {o : ℕ∞} {κ : ConstructionKind} {Ω' Ω : ℕ → Finset (Site C.size)} {i j : ℕ}
  {Y X : Finset (Site C.size)} {q : PairOn N Y} {U : SupportField G Y} {𝔄 : Form1 N C.size}

/-- **The restriction of a pair to a domain of a finer scale is a moved pair** (Core
`def:evaluation-pairs`(iii), the remark after `prop:membership-step`): the restriction to an
admissible domain `X ⊆ Y` at the scale `j ≤ i` of a pair of `𝔈_{i+1}(Y; ρ)`, for a label `Ω`
contained in that of the pair up to `j`, is the moved pair over it with the zero field; when it
satisfies the explicit conditions for the scale `j` on `X` with the radii `ρ⁺`, it is a pair of
`𝔈_j(X; ρ)` of the kind (iii), with the restricted gauge field of the base, the same field of the
move and the same chains. -/
theorem restrict_of_le (h : IsConstructionPair P D R 𝓚 o κ Ω' (i + 1) Y q U 𝔄) (hji : j ≤ i)
    (hXY : X ⊆ Y) (hΩ : ∀ l ≤ j, Ω l ⊆ Ω' l) (hXD : X ∈ D j)
    (hE : HasExplicitConditions P Ω (R.plusBounds P.β j) j (q.restrict hXY)
      (SupportField.restrict X (U.extend 1))) :
    IsConstructionPair P D R 𝓚 o .moved Ω j X (q.restrict hXY)
      (SupportField.restrict X (U.extend 1)) 𝔄 :=
  .step 0 0 h hXY (.moved ((q.restrict hXY).isMoveBy_zero P.setting.hG P.βd (R.ρ₂_pos i).le i _))
    { le := hji
      label := hΩ
      dom := hXD
      explicit := hE
      field := h.isLogMoveField_zero_left.mono hXY
      base := fun hκ ↦ by simp [ConstructionKind.ReadsBaseCurrent] at hκ }

/-- **The restriction of a pair to a domain of a finer scale lies in `𝔈_j(X; θρ)`** when it
satisfies the explicit conditions for the scale `j` on `X` with the radii `θρ` (Core, the remark
after `prop:membership-step`); a moved pair asks no condition of the current of its base. -/
theorem restrict_mem_scaledConstructionPairs
    (h : IsConstructionPair P D R 𝓚 o κ Ω' (i + 1) Y q U 𝔄) (hji : j ≤ i) (hXY : X ⊆ Y)
    (hΩ : ∀ l ≤ j, Ω l ⊆ Ω' l) (hXD : X ∈ D j)
    (hE : HasExplicitConditions P Ω (R.scaledBounds P.β j) j (q.restrict hXY)
      (SupportField.restrict X (U.extend 1))) :
    q.restrict hXY ∈ scaledConstructionPairs P D R 𝓚 Ω j X :=
  ⟨o, .moved, _, 𝔄, h.restrict_of_le hji hXY hΩ hXD hE.plusBounds_of_scaledBounds, hE,
    fun hκ ↦ by simp [ConstructionKind.ReadsBaseCurrent] at hκ⟩

end IsConstructionPair

/-- **The restrictions to the domains of a finer scale, for the full sets** (the geometric step of
[WL] `lem:space-inclusion`(ii), with Core `def:evaluation-pairs`(iii) and the remark after
`prop:membership-step`): let `q` be a pair on a union `Λ` of cubes of `π_m` whose restriction to
every domain `Y ⊆ Λ` of `𝐃_m` is a pair of `𝔈_m(Y; ρ)` for the label `Ω'`, with a formation whose
restrictions to the domains of `𝐃_j` in `Y`, `j < m`, satisfy the explicit conditions for the scale
`j` with the radii `θρ` and the label `Ω ⊆ Ω'` (the content of `prop:membership-step` with the zero
field, with (E2) of the gauge field).  Then the restriction of `q` to every domain `X ⊆ Λ` of `𝐃_j`
is a pair of `𝔈_j(X; θρ)`: `X` lies in the domain of `𝐃_m` in `Λ` formed by the cubes of `π_m`
which meet it (`CubeSystem.exists_superset_mem_domainSites_subset`). -/
theorem restrict_mem_scaledConstructionPairs_of_isUnion {Ω' Ω : ℕ → Finset (Site C.size)}
    {j m : ℕ} (hjm : j < m) (hm : m ≤ C.k) (hΩ : ∀ l ≤ j, Ω l ⊆ Ω' l)
    {Λ X : Finset (Site C.size)} (hΛ : (C.pi m hm).IsUnion Λ) (hX : X ∈ C.domainSites j)
    (hXΛ : X ⊆ Λ) {q : PairOn N Λ}
    (hq : ∀ Y ∈ C.domainSites m, ∀ hY : Y ⊆ Λ, ∃ o κ U 𝔄,
      IsConstructionPair P C.domainSites R 𝓚 o κ Ω' m Y (q.restrict hY) U 𝔄 ∧
        ∀ X ∈ C.domainSites j, ∀ hXY : X ⊆ Y,
          HasExplicitConditions P Ω (R.scaledBounds P.β j) j (q.restrict (hXY.trans hY))
            (SupportField.restrict X (U.extend 1))) :
    q.restrict hXΛ ∈ scaledConstructionPairs P C.domainSites R 𝓚 Ω j X := by
  obtain ⟨Y, hY, hXY, hYΛ⟩ := C.exists_superset_mem_domainSites_subset hX hjm.le hm hΛ hXΛ
  obtain ⟨o, κ, U, 𝔄, h, hE⟩ := hq Y hY hYΛ
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  exact h.restrict_mem_scaledConstructionPairs (Nat.lt_succ_iff.1 hjm) hXY hΩ hX (hE X hX hXY)

/-! ### The roots of the third form of the sets `𝔈°` -/

namespace EvaluationRoots

/-- **The roots of the sets `𝔈°` with the roots of the third form from the sets `𝔈_{m'}(Y; ρ)`**
(Core, the sets `𝔈°` before `prop:deep-membership`: "the restriction to `X̂` of a pair of one of
the sets `𝔈_{m'}(Y; ρ)` of `prop:chain-membership`, for the label, … of any of the five kinds and
with its base and its field of the move"): the roots of the minimisers of `ρ`, and as the pairs of
`chain m' Y` the pairs of `𝔈_{m'}(Y; ρ)` for the label `Ω`, the radii `R` (those of
`prop:chain-membership`), the domains `D` and the classes `𝓚`, with the gauge fields of their
bases. -/
def withConstructionPairs (ρ : EvaluationRoots C G) (P : PairSpaceParams N C G)
    (D : ℕ → Set (Finset (Site C.size))) (R : EvaluationRadii) (𝓚 : ConstructionClasses C G)
    (Ω : ℕ → Finset (Site C.size)) : EvaluationRoots C G where
  minimiser := ρ.minimiser
  minimiser_restrict := ρ.minimiser_restrict
  chain m' Y := {p | ∃ o κ 𝔄, IsConstructionPair P D R 𝓚 o κ Ω m' Y p.1 p.2 𝔄}

variable {ρ : EvaluationRoots C G} {Ω : ℕ → Finset (Site C.size)}

@[simp]
theorem minimiser_withConstructionPairs :
    (ρ.withConstructionPairs P D R 𝓚 Ω).minimiser = ρ.minimiser :=
  rfl

@[simp]
theorem mem_chain_withConstructionPairs {m' : ℕ} {Y : Finset (Site C.size)}
    {p : PairOn N Y × SupportField G Y} :
    p ∈ (ρ.withConstructionPairs P D R 𝓚 Ω).chain m' Y ↔
      ∃ o κ 𝔄, IsConstructionPair P D R 𝓚 o κ Ω m' Y p.1 p.2 𝔄 :=
  Iff.rfl

/-- **A pair of `𝔈_{m'}(Y; ρ)` restricts to a root of the third form** of the sets `𝔈°` on every
`X ⊆ Y` at every scale `m ≤ m'`. -/
theorem restrict_mem_chainRestrict_withConstructionPairs {o : ℕ∞} {κ : ConstructionKind}
    {m m' : ℕ} {X Y : Finset (Site C.size)} {q : PairOn N Y} {U : SupportField G Y}
    {𝔄 : Form1 N C.size} (h : IsConstructionPair P D R 𝓚 o κ Ω m' Y q U 𝔄) (hmm' : m ≤ m')
    (hXY : X ⊆ Y) :
    (q.restrict hXY, SupportField.restrict X (U.extend 1)) ∈
      (ρ.withConstructionPairs P D R 𝓚 Ω).chainRestrict m X :=
  ⟨m', Y, hXY, q, U, hmm', ⟨o, κ, 𝔄, h⟩, rfl⟩

/-- The roots grow with the domains, the radii and the classes of the sets `𝔈_{m'}(Y; ρ)`. -/
theorem withConstructionPairs_mono {D' : ℕ → Set (Finset (Site C.size))} {R' : EvaluationRadii}
    {𝓚' : ConstructionClasses C G} (hD : ∀ i, D i ⊆ D' i) (hR : R ≤ R') (h𝓚 : 𝓚 ≤ 𝓚') :
    ρ.withConstructionPairs P D R 𝓚 Ω ≤ ρ.withConstructionPairs P D' R' 𝓚' Ω :=
  ⟨fun _ _ ↦ subset_rfl, fun _ _ _ ⟨o, κ, 𝔄, h⟩ ↦ ⟨o, κ, 𝔄, h.mono hD hR h𝓚⟩⟩

end EvaluationRoots

end WilsonLoop

end CoreLean
