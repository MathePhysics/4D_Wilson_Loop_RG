module

public import CoreLean.WilsonLoop.Core.ActivityPairUnion

/-!
# The vanishing of the activities — `lem:fluctuation-identity`(iii)

The Core's `lem:fluctuation-identity`(iii) (`Continuum Limit Drafts/BALABAN_CORE.tex`): "for every
nonempty union `Z` of cubes of `π_{n+1}`, `𝖧(Z) = 0` unless `D^# ⊂ Z` and every linked class of
`Z` meets `Λ`".  The activity `𝖧(Z) = Σ_{Z₀} 𝖧(Z, Z₀)` (`def:fluctuation-activities`(v)) vanishes
when the integrands `𝖥(Z₀)` of all its pairs `(Z, Z₀)` vanish, and `𝖥(Z₀)` vanishes unless `Z₀` is
a set `Z₀(𝐃, P)`.

## Main statements

* `FluctuationData.activity_paramTerm_eq_zero_of_resummedTerm_eq_zero`: `𝖧(Z) = 0` if `𝖥(Z₀) = 0`
  for all the pairs `(Z, Z₀)`.
* `FluctuationData.activity_paramTerm_eq_zero_of_not_subset`: **`𝖧(Z) = 0` unless `D^# ⊆ Z`.**
* `FluctuationData.activity_paramTerm_eq_zero_of_disjoint`: **`𝖧(Z) = 0` if a linked class of `Z`
  misses `Λ`**, for a union `Λ` of cubes which every domain and every bond meets and which contains
  the sets `D_G`.

## Implementation notes

* **`Λ` is not part of the geometry**: the statement takes a union `Λ` of cubes of `π_{n+1}` with
  the properties of the Core's `Λ` which the proof uses: every domain and every bond meets it
  (`def:fluctuation-data`: the domains `Y ∈ 𝐃_n` which meet `Λ`, the bonds of `𝖻^*(Λ)`), and it
  contains the sets `D_G`.  The geometry is asked to be connected
  (`FluctuationGeometry.IsConnected`) and the grids nested.

## References

* Core, `lem:fluctuation-identity`(iii) and its proof, `def:fluctuation-data`,
  `def:fluctuation-activities`(ii)–(v).
-/

@[expose] public section

open Finset SimpleGraph

noncomputable section

namespace CoreLean.WilsonLoop

section Zero

variable {n : ℕ} {g G : CubeGrid n} {T F W ι 𝔊 E' : Type*} [Fintype T] [DecidableEq T]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] {K : FluctuationGeometry T ι 𝔊 g.Idx} {c : FibrePairing F W}
  {O : Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W}

/-- `f(Z₀; s)` of the zero integrand vanishes. -/
theorem paramIntegral_zero (a : (T → F) × (T → F)) (Z₀ : Finset g.Idx) (s : G.Idx → ℂ) :
    paramIntegral K c O a Z₀ (fun _ ↦ (0 : E')) s = 0 := by
  simp [paramIntegral_def, ConditioningOperators.condIntegral_def,
    ConditioningOperators.condTerm_zero_right]

end Zero

namespace FluctuationData

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} {T F W P ι 𝔊 : Type*} {E : 𝔊 → Type*}
  [Fintype T] [DecidableEq T] [Fintype ι] [Fintype 𝔊] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [CompleteSpace E'] (D : FluctuationData T F P ι 𝔊 E) (K : FluctuationGeometry T ι 𝔊 g.Idx)
  (m : ContinuousMultilinearMap ℂ E E') (c : FibrePairing F W)
  (O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W) (l : P)
  (μ : (T → F) × (T → F))

omit [NeZero n] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [CompleteSpace E'] in
/-- **`𝖥(Z₀) = 0` unless `Z₀` is a set `Z₀(𝐃, P)`.** -/
theorem resummedTerm_eq_zero_of_forall_ne {Z₀ : Finset g.Idx}
    (h : ∀ 𝒟 P, K.pairUnion 𝒟 P ≠ Z₀) (A : T → F) : D.resummedTerm K m l Z₀ A = 0 :=
  FluctuationGeometry.pairSum_eq_zero fun 𝒟 B _ hB ↦ absurd hB (h 𝒟 B)

/-- **The activity vanishes if the integrands of its pairs do**: `𝖧(Z) = 0` if `𝖥(Z₀) = 0` for all
the pairs `(Z, Z₀)`, with any mean. -/
theorem activity_paramTerm_eq_zero_of_resummedTerm_eq_zero {Z : Finset G.Idx}
    (h : ∀ Z₀, IsActivityPair g G Z Z₀ → ∀ A, D.resummedTerm K m l Z₀ A = 0) :
    activity g G (D.paramTerm K m c O l μ) Z = 0 := by
  refine activity_eq_zero fun Z₀ hZ₀ ↦ ?_
  have h0 : D.paramTerm K m c O l μ Z₀ = 0 := funext fun s ↦ by
    have : D.resummedTerm K m l Z₀ = fun _ ↦ 0 := funext (h Z₀ hZ₀)
    rw [paramTerm_def, this, paramIntegral_zero, Pi.zero_apply]
  rw [activityTerm_def, h0, ParamExp.coeff_zero]

/-- **`lem:fluctuation-identity`(iii), the vanishing (Core: "`𝖧(Z) = 0` unless `D^# ⊂ Z`")**: the
activity `𝖧(Z)` vanishes unless `Z` contains the sets `D_G` of all the marks, with any mean.  A set
`Z₀` with `Z'₀ ⊆ Z` and `𝖥(Z₀) ≠ 0` contains `D^#`, whose cubes of `π_{n+1}` then lie in `Z'₀`. -/
theorem activity_paramTerm_eq_zero_of_not_subset {Z : Finset G.Idx}
    (hZ : ¬∀ x, K.markedCover g G x ⊆ Z) : activity g G (D.paramTerm K m c O l μ) Z = 0 := by
  refine D.activity_paramTerm_eq_zero_of_resummedTerm_eq_zero K m c O l μ fun Z₀ hZ₀ ↦
    D.resummedTerm_eq_zero_of_not_subset K m l fun h ↦ hZ fun x ↦ ?_
  exact (CubeGrid.cover_mono ((K.markedCubes_subset_markedUnion (mem_univ x)).trans h)).trans
    ((CubeGrid.cover_subset_activityCentre Z₀).trans hZ₀.activityCentre_subset)

/-- **`lem:fluctuation-identity`(iii), the vanishing (Core: "`𝖧(Z) = 0` unless every linked class
of `Z` meets `Λ`")**: for a union `Λ` of cubes of `π_{n+1}` which every domain and every bond meets
and which contains the sets `D_G` (`def:fluctuation-data`: the domains `Y ∈ 𝐃_n` which meet `Λ`,
the bonds of `𝖻^*(Λ)`, `D_G ⊂ Λ`), a connected geometry and nested grids, the activity `𝖧(Z)`
vanishes if a linked class `C` of `Z` does not meet `Λ`, with any mean.

The Core's proof: "a component of `Z₀` contains a domain `Y`, […] the cubes of the ends of a bond of
`S`, […] or cubes of a set `D_G`; so a class `Cⁱ` which does not meet `Λ` contains no `Zⁱ₀`".  A
pair `(Z, Z₀)` has a cube `q` of `Z₀` centred in `C`
(`IsActivityPair.exists_activityCentre_singleton_subset`); if `Z₀ = Z₀(𝐃, P)`, the cube `q` lies in
a set `D_G`, whose cube of `π_{n+1}` containing `q` lies in `C ∩ Λ`, or in a domain or the ends of
a bond, connected, whose centre then lies in `C` and contains its cubes of `π_{n+1}`, one of which
lies in `Λ`. -/
theorem activity_paramTerm_eq_zero_of_disjoint (hg : g.side ∣ G.side) (hK : K.IsConnected)
    {Λ : Finset G.Idx} (hY : ∀ y, ¬Disjoint (CubeGrid.cover g G (K.domainCubes y)) Λ)
    (hB : ∀ b, ¬Disjoint (CubeGrid.cover g G (K.endCubes b)) Λ)
    (hD : ∀ x, K.markedCover g G x ⊆ Λ) {Z C : Finset G.Idx}
    (hC : C ∈ (Cubes.linkedClasses (K.markedCover g G) Z).parts) (hCΛ : Disjoint C Λ) :
    activity g G (D.paramTerm K m c O l μ) Z = 0 := by
  refine D.activity_paramTerm_eq_zero_of_resummedTerm_eq_zero K m c O l μ fun Z₀ hZ₀ ↦
    D.resummedTerm_eq_zero_of_forall_ne K m l fun 𝒟 P hP ↦ ?_
  have hCZ : C ⊆ Z := (Cubes.linkedClasses (K.markedCover g G) Z).le hC
  have hsep : (wallGraph (ZMod G.num)).Separated (C : Set G.Idx) ↑(Z \ C) :=
    separated_sdiff_of_mem_parts hC Cubes.wallGraph_le_linkGraph
  rw [← union_sdiff_of_subset hCZ] at hZ₀
  obtain ⟨c, hc⟩ := nonempty_iff_ne_empty.2 ((Cubes.linkedClasses (K.markedCover g G) Z).ne_bot hC)
  obtain ⟨q, hq, hqC, -⟩ := hZ₀.exists_activityCentre_singleton_subset hg hsep hc
  have hpq : CubeGrid.parent g G q ∈ C := hqC (CubeGrid.parent_mem_activityCentre_singleton q)
  -- a connected union of cubes of `Z₀` which contains `q` is centred in `C`, so misses `Λ`
  have hW : ∀ W : Finset g.Idx, Cubes.IsConn W → W ⊆ Z₀ → q ∈ W →
      ¬Disjoint (CubeGrid.cover g G W) Λ → False := fun W hW hWZ hqW hWΛ ↦ by
    have hWC := (CubeGrid.activityCentre_subset_or_subset hg hsep hW
      ((CubeGrid.activityCentre_mono hWZ).trans hZ₀.activityCentre_subset)).resolve_right fun h ↦
        (mem_sdiff.1 (h (CubeGrid.activityCentre_mono (singleton_subset_iff.2 hqW)
          (CubeGrid.parent_mem_activityCentre_singleton q)))).2 hpq
    exact hWΛ (hCΛ.mono_left ((CubeGrid.cover_subset_activityCentre W).trans hWC))
  rw [← hP] at hq
  rcases FluctuationGeometry.mem_pairUnion.1 hq with hq | ⟨b, hb, hqb⟩
  · rcases FluctuationGeometry.mem_baseUnion.1 hq with ⟨y, hy, hqy⟩ | ⟨x, hqx⟩
    · exact hW _ (hK.isConn_domainCubes y) (hP ▸ (K.domainCubes_subset_baseUnion hy).trans
        (K.baseUnion_subset_pairUnion 𝒟 P)) hqy (hY y)
    · exact disjoint_left.1 hCΛ hpq (hD x (FluctuationGeometry.mem_markedCover.2 ⟨q, hqx, rfl⟩))
  · exact hW _ (hK.isConn_endCubes b) (hP ▸ K.endCubes_subset_pairUnion hb) hqb (hB b)

end FluctuationData

end CoreLean.WilsonLoop
