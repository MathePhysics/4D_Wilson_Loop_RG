import CoreLean.WilsonLoop.Core.DeterminantPolymerCongr
import CoreLean.WilsonLoop.Core.JacobianLevelLocality
import CoreLean.WilsonLoop.Core.StepWalksExistence
import CoreLean.WilsonLoop.Core.SupportedConfigBridge

/-!
# The quadruple of a pair — `lem:space-admissible`, `lem:pair-terms`(ii)

The determinant terms `𝖤^d(X)` of `lem:determinant-polymers` are functions of the quadruples
`(𝐔, K, ψ, p)` on `T^{(0)}`.  The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) reads them on
the set `𝔓_X` of the pairs `(𝐔, 𝐉)` on the bonds of a polymer `X` which satisfy the conditions
(i)–(iii) of `def:pair-space` (`lem:pair-terms`): a pair of `𝔓_X` with the forms `K`, `ψ`, `p` of
its second entry (`def:local-divergence-form`) has the quadruple `q₁ = (𝐔, K, ψ, p'')` of
`lem:space-admissible`, where `p''` is `p + (D^*_U - D^*_𝐔)K + (D_U - D_𝐔)ψ` at the interior bonds
of `X` and `0` at its other bonds, so that `𝐉 = D^*_𝐔K + D_𝐔ψ + p''` at the interior bonds; `q₁`
is admissible on `X⁻` for the local domains `𝔔_{ΓX}` of the walks of the step, and `𝖤^d(X)` at
`q₁` does not depend on the forms (`lem:pair-terms`(ii), "the function of the pair").

## Main definitions

* `CoreLean.WilsonLoop.SecondEntryForms.secondEntry`: the second entry `D^*_U K + D_U ψ + p` of
  forms; `SecondEntryForms.withConfig`: the forms `(K, ψ, p'')` with the remainder `p''` of a second
  entry with respect to another configuration; `SecondEntryForms.cast`: the transport of forms
  along an equality of sizes.
* `CoreLean.WalkFamilies.Quad.ofForms`: the quadruple of a configuration and forms.
* `CoreLean.WilsonLoop.pairQuad`: the quadruple `q₁` of a pair and forms of its second entry, on
  the lattice `T^{(0)}` of the walks.
* `CoreLean.WilsonLoop.pairConditionsSet`: the set `𝔓_X` of `lem:pair-terms`.

## Main statements

* `CoreLean.WilsonLoop.SecondEntryForms.IsFormOf.withConfig_p`: `p''` is the Core's
  `p + (D^*_U - D^*_𝐔)K + (D_U - D_𝐔)ψ` at the interior bonds.
* `CoreLean.WilsonLoop.pairQuad_J_cast`: the second entry of `q₁` is `𝐉` at the interior bonds.
* `CoreLean.WilsonLoop.PairOn.gauge_mem_pairConditionsSet` (sorried): `𝔓_X` is invariant under the
  gauge transformations with values in `G` (the remark after `def:pair-space`).
* `CoreLean.WilsonLoop.admissible_pairQuad` (sorried): **`lem:space-admissible`**, `q₁` is
  admissible on `X⁻` for `𝔔_{ΓX}`.
* `CoreLean.WilsonLoop.WalkTermFamily.IsPairFunction.determinantPolymerTerm_pairQuad_eq`:
  **`lem:pair-terms`(ii), the function of the pair**: `𝖤^d(X)` at `q₁` does not depend on the
  forms, for the quadruples admissible on `X⁻`.

## Implementation notes

* `p''` is defined as the remainder `𝐉 - D^*_𝐔K - D_𝐔ψ` at the interior bonds
  (`SecondEntryForms.withConfig`); by `eq:divergence-form` it is the Core's
  `p + (D^*_U - D^*_𝐔)K + (D_U - D_𝐔)ψ` (`IsFormOf.withConfig_p`).
* The pairs are ours (`PairOn N X` on a `Finset` of sites of the cube system), and the quadruples
  are on the lattice `T^{(0)}` of upstream's sequence, of the same size; the quadruple is
  transported along the equality of the sizes.
* `𝔓_X` drops the condition (iv) of `pairSpace` (the derived configurations), which
  `lem:pair-terms` does not ask.

## References

* Core `def:pair-space`, the remark after it, `def:local-divergence-form`,
  `lem:space-admissible`, `lem:pair-terms`, `lem:unit-second-entry`, `def:unit-walks`.
-/

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal RetainedUnit

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

/-! ### Forms of a second entry with respect to another configuration -/

namespace SecondEntryForms

variable [NeZero n]

/-- **The second entry of forms** `D^*_U K + D_U ψ + p` (Core, `eq:divergence-form`), with the
differences at the spacing `a`. -/
def secondEntry (F : SecondEntryForms N n) (a : ℂ) (U : Config N n) : Form1 N n :=
  Ds2 a U F.K + D0 a U F.ψ + F.p

open Classical in
/-- **The forms of a second entry with respect to the configuration `U`** (Core,
`lem:space-admissible`): `K` and `ψ`, and the remainder `p'' = 𝐉 - D^*_U K - D_U ψ` at the interior
bonds of `X`, `0` at the other bonds, so that `𝐉 = D^*_U K + D_U ψ + p''` at the interior bonds
(`apply_eq_secondEntry_withConfig`). -/
def withConfig (F : SecondEntryForms N n) (a : ℂ) (U : Config N n) (X : Finset (Site n))
    (J : bondsIn X → Mat) : SecondEntryForms N n where
  K := F.K
  ψ := F.ψ
  p μ x := if h : (μ, x) ∈ innerBondsIn X then
    J ⟨(μ, x), innerBondsIn_subset_bondsIn X h⟩ - Ds2 a U F.K μ x - D0 a U F.ψ μ x else 0

variable {F : SecondEntryForms N n} {a : ℂ} {U : Config N n} {X : Finset (Site n)}
  {J : bondsIn X → Matrix (Fin N) (Fin N) ℂ}

@[simp]
theorem withConfig_K : (F.withConfig a U X J).K = F.K :=
  rfl

@[simp]
theorem withConfig_ψ : (F.withConfig a U X J).ψ = F.ψ :=
  rfl

theorem withConfig_p_of_mem {b : Fin 4 × Site n} (hb : b ∈ innerBondsIn X) :
    (F.withConfig a U X J).p b.1 b.2 =
      J ⟨b, innerBondsIn_subset_bondsIn X hb⟩ - Ds2 a U F.K b.1 b.2 - D0 a U F.ψ b.1 b.2 :=
  dite_eq_left hb

theorem withConfig_p_of_notMem {b : Fin 4 × Site n} (hb : b ∉ innerBondsIn X) :
    (F.withConfig a U X J).p b.1 b.2 = 0 :=
  dite_eq_right hb

/-- **`𝐉 = D^*_U K + D_U ψ + p''` at the interior bonds** (Core, `lem:space-admissible`). -/
theorem apply_eq_secondEntry_withConfig {b : Fin 4 × Site n} (hb : b ∈ innerBondsIn X) :
    J ⟨b, innerBondsIn_subset_bondsIn X hb⟩ = (F.withConfig a U X J).secondEntry a U b.1 b.2 := by
  simp only [secondEntry, Pi.add_apply, withConfig_K, withConfig_ψ, withConfig_p_of_mem hb]
  abel

/-- **`p''` is the Core's `p + (D^*_{U₀} - D^*_U)K + (D_{U₀} - D_U)ψ`** at the interior bonds
(Core, `lem:space-admissible`), for forms of the second entry with respect to `U₀`. -/
theorem IsFormOf.withConfig_p {G : GaugeGroup N} {U₀ : Config N n} (h : F.IsFormOf G a U₀ X J)
    {b : Fin 4 × Site n} (hb : b ∈ innerBondsIn X) :
    (F.withConfig a U X J).p b.1 b.2 = F.p b.1 b.2 + (Ds2 a U₀ F.K b.1 b.2 - Ds2 a U F.K b.1 b.2) +
      (D0 a U₀ F.ψ b.1 b.2 - D0 a U F.ψ b.1 b.2) := by
  rw [withConfig_p_of_mem hb, h.eq b hb]
  abel

end SecondEntryForms

/-! ### The transport of forms along an equality of sizes -/

namespace SecondEntryForms

variable {n' : ℕ}

/-- **The forms on the lattice with `n' = n` sites per side.** -/
def cast (h : n = n') (F : SecondEntryForms N n) : SecondEntryForms N n' :=
  h ▸ F

@[simp]
theorem cast_rfl (F : SecondEntryForms N n) : F.cast rfl = F :=
  rfl

/-- **The second entry of transported forms is the transported second entry.** -/
theorem secondEntry_cast_apply_cast [NeZero n] [NeZero n'] (h : n = n')
    (F : SecondEntryForms N n) (a : ℂ) (U : Config N n) (μ : Fin 4) (x : Site n) :
    (F.cast h).secondEntry a (U.cast h) μ (x.cast h) = F.secondEntry a U μ x := by
  subst h
  rfl

end SecondEntryForms

end WilsonLoop

/-! ### The quadruple of a configuration and forms -/

namespace WalkFamilies

variable {T : SeqDom}

/-- **The quadruple `(U, K, ψ, p)` of a configuration and forms** on `T^{(0)}`. -/
def Quad.ofForms (U : Config N (SequenceAverages.N0 T))
    (F : WilsonLoop.SecondEntryForms N (SequenceAverages.N0 T)) : Quad T N :=
  ⟨U, F.K, F.ψ, F.p⟩

@[simp]
theorem Quad.ofForms_U (U : Config N (SequenceAverages.N0 T))
    (F : WilsonLoop.SecondEntryForms N (SequenceAverages.N0 T)) : (Quad.ofForms U F).U = U :=
  rfl

/-- The second entry of the quadruple of forms is the second entry of the forms. -/
theorem Quad.ofForms_J (U : Config N (SequenceAverages.N0 T))
    (F : WilsonLoop.SecondEntryForms N (SequenceAverages.N0 T)) :
    (Quad.ofForms U F).J = F.secondEntry (PairConcrete.aC T) U :=
  rfl

end WalkFamilies

namespace WilsonLoop

open WalkFamilies

/-! ### The quadruple of a pair -/

section PairQuad

variable [NeZero n] {T : SeqDom} {X : Finset (Site n)}

/-- **The quadruple `q₁ = (𝐔, K, ψ, p'')` of a pair and forms of its second entry** (Core,
`lem:space-admissible`), on the lattice `T^{(0)}` of the walks, of the size `n` of the pair: the
configuration `𝐔` of the pair, the forms `K`, `ψ`, and the remainder `p'' = 𝐉 - D^*_𝐔K - D_𝐔ψ` at
the interior bonds of `X`, `0` at the other bonds. -/
def pairQuad (h : n = SequenceAverages.N0 T) (q : PairOn N X) (F : SecondEntryForms N n) :
    Quad T N :=
  Quad.ofForms (q.toConfig.cast h) ((F.withConfig (PairConcrete.aC T) q.toConfig X q.J).cast h)

@[simp]
theorem pairQuad_U (h : n = SequenceAverages.N0 T) (q : PairOn N X) (F : SecondEntryForms N n) :
    (pairQuad h q F).U = q.toConfig.cast h :=
  rfl

/-- **The second entry of `q₁` is `𝐉` at the interior bonds of `X`** (Core,
`lem:space-admissible`: `𝐉 = D^*_𝐔K + D_𝐔ψ + p''` at the interior bonds). -/
theorem pairQuad_J_cast [NeZero (SequenceAverages.N0 T)] (h : n = SequenceAverages.N0 T)
    (q : PairOn N X) (F : SecondEntryForms N n) {b : Fin 4 × Site n} (hb : b ∈ innerBondsIn X) :
    (pairQuad h q F).J b.1 (b.2.cast h) = q.J ⟨b, innerBondsIn_subset_bondsIn X hb⟩ := by
  rw [pairQuad, Quad.ofForms_J, SecondEntryForms.secondEntry_cast_apply_cast]
  exact (SecondEntryForms.apply_eq_secondEntry_withConfig hb).symm

end PairQuad

/-! ### The pairs of `𝔓_X` -/

section PairConditions

variable (C : CubeSystem) (G : GaugeGroup N) (βd Br : ℝ) (j : ℕ) (X : Finset (Site C.size))
  (α₀ α₁ γ₀ : ℝ)

/-- **`𝔓_X`** (Core, `lem:pair-terms`): the pairs on the bonds of `X` with a representative which
satisfies the conditions (i)–(iii) of `def:pair-space` (`IsPairSpaceRep`), at the scale `j`, with
the constants `α₀`, `α₁`, `γ₀`, `B_r` and the Hölder exponent `β_d`. -/
def pairConditionsSet : Set (PairOn N X) :=
  {q | ∃ U A', IsPairSpaceRep C G βd Br j α₀ α₁ γ₀ q U A'}

variable {C G βd Br j X α₀ α₁ γ₀}

/-- **`𝔘^c_j(X; α₀, α₁, γ₀) ⊆ 𝔓_X`.** -/
theorem pairSpace_subset_pairConditionsSet [NeZero N] (P : PairSpaceParams N C G) :
    pairSpace P j X α₀ α₁ γ₀ ⊆ pairConditionsSet C G P.βd P.Br j X α₀ α₁ γ₀ :=
  fun _ ⟨U, A', h, _⟩ ↦ ⟨U, A', h⟩

/-- **`𝔓_X` is invariant under the gauge transformations with values in `G`** (Core, the remark
after `def:pair-space`): `u` carries the real part `U` to `U^u`, the form `A'` to `Ad_u A'`, the
gauges `v` of the boxes to `v u⁻¹` and the forms `K`, `ψ`, `p` of the second entry to their
transforms, with the same norms and Hölder seminorms (`Ad_u` is an isometry, and the transports
along the shortest paths of the seminorms, which lie in `X`, are covariant).  Only the values of `u`
at the sites of `X` enter. -/
theorem PairOn.gauge_mem_pairConditionsSet {q : PairOn N X}
    (hq : q ∈ pairConditionsSet C G βd Br j X α₀ α₁ γ₀) {u : Site C.size → GLN}
    (hu : ∀ x ∈ X, u x ∈ G.carrier) :
    q.gauge u ∈ pairConditionsSet C G βd Br j X α₀ α₁ γ₀ := by
  sorry

end PairConditions

/-! ### The admissibility of the quadruple and the function of the pair -/

/-- **`lem:space-admissible`**: in the setting of `lem:unit-second-entry` (the thresholds of its
numbers and of the step, as in `exists_isSecondEntryWalks`), let `Z ⊆ 𝒪 = Ω_{n+1}` be a union of
cubes of `π_{n+1}` and let `α₀, α₁, γ₀ > 0` and `B_r ≥ 1` with `4 M B_r α₀ + 2 α₁ < L c'_Γ` and
`7γ₀ < γ` (`eq:space-admissible`).  Let `(𝐔, 𝐉)` be a pair on the bonds of `Z` which satisfies the
conditions (i)–(iii) of `def:pair-space` for the scale `n + 1` with a representative `(U, A')` and
the forms `K`, `ψ`, `p` of its second entry, with the Hölder exponent `β` of `𝔔^γ_v` as `β_d`.
Then the quadruple `q₁ = (𝐔, K, ψ, p'')` is admissible on `Z⁻` for the local domains `𝔔_{ΓX}`
(`WalkNumbers.qGamX`). -/
theorem admissible_pairQuad {G : GaugeGroup N} [NeZero N] {L : ℕ} (hL : 28 ≤ L) :
    ∀ β : ℝ, 0 < β → β < 1 → ∃ (c a γU ϱ : ℝ) (mw₀ Rw : ℕ), 0 < c ∧ 0 < a ∧ 0 < γU ∧
    ∀ γ, 0 < γ → γ ≤ γU → ∀ d : WalkNumbers, d.IsSmall c a → ∀ mw, mw₀ ≤ mw →
    ∀ (C : CubeSystem) {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R] (D : DomainSeq C.toScales C.eM he R)
      (n : ℕ) (hn : n + 1 ≤ C.k), IsWalkStep L mw ϱ Rw D.toSeqDom n →
    ∀ hmw hC hM hR
      (hD : GridDirichlet (retainedBaseReblock (oldSeq D.toSeqDom n) mw hmw hC) hM hR Set.univ),
    ∀ F : Finset (C.pi (n + 1) hn).Idx,
      C.toTorus ((C.pi (n + 1) hn).unionSites F) ⊆ stepO D.toSeqDom n →
    ∀ {Br α₀ α₁ γ₀ : ℝ}, 1 ≤ Br → 0 < α₀ → 0 < α₁ → 0 < γ₀ →
      4 * C.M * Br * α₀ + 2 * α₁ < C.L * d.cGam' → 7 * γ₀ < γ →
    ∀ (q : PairOn N ((C.pi (n + 1) hn).unionSites F)) U A',
      IsPairSpaceConfigRep C G Br (n + 1) α₀ α₁ q U A' → (∀ b, q.J b ∈ G.lieC) →
    ∀ Fm : SecondEntryForms N C.size,
      Fm.IsFormOf G (C.spacing 0) (U.extend 1).toConfig _ q.J →
      Fm.IsOfSizeOn (U.extend 1).toConfig ((C.pi (n + 1) hn).unionSites F)
        ((C.pi (n + 1) hn).unionSites F) (n + 1) β γ₀ →
      WalkFamilies.Admissible hD (200 * D.toSeqDom.L) (d.qGamX G hM hR n γ β)
        (((C.pi (n + 1) hn).cast D.size_eq_N0).innerSites F) (pairQuad D.size_eq_N0 q Fm) := by
  sorry

/-- The sites of `X⁻` lie in `X`. -/
theorem CubeGrid.innerSites_subset_unionSites [NeZero n] (g : CubeGrid n) (X : Finset g.Idx) :
    g.innerSites X ⊆ g.unionSites X :=
  fun x hx ↦ mem_coe.2 (mem_unionSites.2 (hx x (by simp)))

/-- The sites of `X⁻` in a transported grid are transported sites of `X`. -/
theorem CubeGrid.innerSites_cast_subset [NeZero n] {n' : ℕ} [NeZero n'] (g : CubeGrid n)
    (h : n = n') (X : Finset g.Idx) :
    (g.cast h).innerSites X ⊆ Site.cast h '' (g.unionSites X : Set (Site n)) := by
  intro y hy
  refine ⟨y.cast h.symm, mem_coe.2 (mem_unionSites.2 ?_), Site.cast_cast_symm h y⟩
  rw [← CubeGrid.cubeOf_cast_cast g h, Site.cast_cast_symm]
  exact hy y (by simp)

/-- **`lem:pair-terms`(ii), the function of the pair**: for a family whose terms depend on the
second entry only (`lem:second-entry`(i)), `𝖤^d(X)` takes the same value at the quadruples `q₁` of
a pair with two choices of the forms of its second entry, if both are admissible on `X⁻`
(`admissible_pairQuad`) and `X⁻` lies in the pair's set `X` (`CubeGrid.innerSites_cast_subset`). -/
theorem WalkTermFamily.IsPairFunction.determinantPolymerTerm_pairQuad_eq [NeZero n]
    {G : GaugeGroup N} (hG : G.LieInput) {T : SeqDom} [NeZero (SequenceAverages.N0 T)]
    {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {hD : GridDirichlet T hM hR Set.univ} {RW : ℕ}
    {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)} {F : DataFamily hD RW N}
    (hF : F.IsPairFunction 𝔔) {g : CubeGrid (SequenceAverages.N0 T)} {ρ : ℕ} (hρ : 1 ≤ ρ)
    {Sb : Finset (SequenceIndex.LBond T)} {Xc : Finset g.Idx} (h : n = SequenceAverages.N0 T)
    {X : Finset (Site n)} (hX : g.innerSites Xc ⊆ Site.cast h '' (X : Set (Site n)))
    {q : PairOn N X} {Fm Fm' : SecondEntryForms N n}
    (hΦ : WalkFamilies.Admissible hD RW 𝔔 (g.innerSites Xc) (pairQuad h q Fm))
    (hΦ' : WalkFamilies.Admissible hD RW 𝔔 (g.innerSites Xc) (pairQuad h q Fm')) :
    F.determinantPolymerTerm hG (pairQuad h q Fm) g ρ Sb Xc =
      F.determinantPolymerTerm hG (pairQuad h q Fm') g ρ Sb Xc := by
  refine hF.determinantPolymerTerm_congr hG hρ hΦ hΦ' rfl fun μ y hy ↦ ?_
  obtain ⟨x, rfl⟩ := Site.cast_surjective h y
  have hb : (μ, x) ∈ innerBondsIn X := by
    refine mem_innerBondsIn.2 fun ν hν ↦ ?_
    obtain ⟨h₁, h₂⟩ := hy ν hν
    rw [← Site.cast_unit h ν, ← Site.cast_sub] at h₂
    exact ⟨plaqIn_coe_iff.1 ((LatticePaths.plaqIn_image_cast h).1 (h₁.mono hX)).swap,
      plaqIn_coe_iff.1 ((LatticePaths.plaqIn_image_cast h).1 (h₂.mono hX)).swap⟩
  exact (pairQuad_J_cast h q Fm hb).trans (pairQuad_J_cast h q Fm' hb).symm

end WilsonLoop

end CoreLean
