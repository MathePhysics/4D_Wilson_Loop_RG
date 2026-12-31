module

public import CoreLean.WilsonLoop.Core.CellBalls
public import CoreLean.WilsonLoop.Core.LocalisationGrid
public import CoreLean.WilsonLoop.Core.WalkParameters
public import CoreLean.UnitWalksStatement

/-!
# Families of walk terms of two runs

The walks of two runs have the same cubes, so they have the same parameters, and the difference of
two operators with parameters is the sum of the defects of the terms.

## Main definitions

* `IsSameCube`, `IsSameWalk`: the same cube and the same walk in the two runs.
* `HasDefectBounds`, `AreCloseFamiliesAt`: the closeness of two families of walk terms at
  corresponding quadruples.

## Main statements

* `IsSameWalk.walkParam_eq`: the parameters `s_ω` of the same walk in the two runs agree.
* `HasDefectBounds.hasSum_defect`: `Π K^B(s) f - K^A(s) Π f = Σ_ι s_ι (Π K^B_ι - K^A_ι Π) f`, when
  the two series converge.

## Implementation notes

* A parameter `s(Δ)` enters `s_ω` when the cube `Δ` contains a site of `X(ω)`, and the two runs have
  different sites.  The incidences agree because all cubes are unions of cells of the lattice
  `T^{(0)}` of run A (`SeqDom.IsCellBall`).

## References

* Supplement `sec:two-run-families`, `def:two-run-families`, `lem:two-run-parameter-operators`.
* Core `def:parameter-operators`(iii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies

variable {N : ℕ}

namespace WilsonLoop

/-! ### Close families -/

section Close

variable {A : SeqDom} (sh : A.IsLocalShift) {hM : 12 ≤ A.L ^ A.mM} {hR : 12 * A.L ≤ A.R}
  {hM' : 12 ≤ sh.fine.L ^ sh.fine.mM} {hR' : 12 * sh.fine.L ≤ sh.fine.R}
  {ΩA : Set (Tor (ellT A.L A.mT))} {ΩB : Set (Tor (ellT sh.fine.L sh.fine.mT))}
  {hD : GridDirichlet A hM hR ΩA} {hD' : GridDirichlet sh.fine hM' hR' ΩB} {RW RW' : ℕ}

/-- **The same cube in the two runs**: the scale of run B is one more, and the centres agree
(Supplement `sec:two-run-families`: the cubes of the walks of the two runs are the same). -/
def IsSameCube (q : Cube A hM hR) (q' : Cube sh.fine hM' hR') : Prop :=
  (q'.1 : ℕ) = q.1 + 1 ∧ cubeC hM' hR' (q := q') = cubeC hM hR (q := q)

/-- **The same walk in the two runs**: the same cubes with the same radii. -/
def IsSameWalk (ω : RWalk hD RW) (ω' : RWalk hD' RW') : Prop :=
  List.Forall₂ (fun c c' ↦ IsSameCube sh c.1 c'.1 ∧ c'.2 = c.2) ω.cubes ω'.cubes

variable {E₁ E₂ F₁ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℂ E₂] [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂]
  [NormedSpace ℂ F₂] {IA IB : Type}

open Classical in
/-- **The bounds of the defects** `D_ι = Π K^B_ι - K^A_ι Π` of two families at one pair of
quadruples (Supplement `def:two-run-families`), for the walks of the set `Y`, with the numbers
`ε b'_ι`: the defect reads the last cube `□̃^{r+5}`, vanishes off the first, and has the bound (W1)
with the block norm of run A on the left and that of run B on the right. -/
structure HasDefectBounds (κ₁ : ObjKind (N := N) (S := sh.fine) F₁)
    (κ₂ : ObjKind (N := N) (S := A) E₂) (π₁ : F₁ → E₁) (π₂ : F₂ → E₂)
    (Y : Set (Tor (ellT A.L A.mT))) (ωA : IA → RWalk hD RW) (KA : IA → Quad A N → E₁ →L[ℂ] E₂)
    (ωB : IB → RWalk hD' RW') (KB : IB → Quad sh.fine N → F₁ →L[ℂ] F₂) (ΦA : Quad A N)
    (ΦB : Quad sh.fine N) (p : ℤ) (B ε δ : ℝ) (e : IA ≃ IB) (b : IA → ℝ) : Prop where
  /-- The two families have the same walks. -/
  walk : ∀ ι, IsSameWalk sh (ωA ι) (ωB (e ι))
  /-- The numbers `b'_ι` are nonnegative. -/
  nonneg : ∀ ι, 0 ≤ b ι
  /-- (W3) for the numbers `b'_ι`. -/
  majorant : ∀ (q : Cube A hM hR) (r : ℕ) (s : Finset IA), (∀ ι ∈ s, (ωA ι).first = (q, r)) →
    ∑ ι ∈ s, b ι ≤ B
  /-- The defect reads its argument on the last cube. -/
  reads_last : ∀ ι, (ωB (e ι)).X ⊆ sh.fine.ef ⁻¹' Y → ∀ f f',
    κ₁.rest (enl (ωB (e ι)).last.1 ((ωB (e ι)).last.2 + 5)) f =
      κ₁.rest (enl (ωB (e ι)).last.1 ((ωB (e ι)).last.2 + 5)) f' →
    π₂ (KB (e ι) ΦB f) - KA ι ΦA (π₁ f) = π₂ (KB (e ι) ΦB f') - KA ι ΦA (π₁ f')
  /-- The defect vanishes off the first cube. -/
  vanishes_first : ∀ ι, (ωB (e ι)).X ⊆ sh.fine.ef ⁻¹' Y → ∀ f (y : Bp A),
    y.1 ∉ enl (ωA ι).first.1 ((ωA ι).first.2 + 5) →
      κ₂.blk ΦA.U (π₂ (KB (e ι) ΦB f) - KA ι ΦA (π₁ f)) y = 0
  /-- The bound (W1) of the defect.  The point `z` is `y`, as a point of the finest lattice of
  run B. -/
  bound : ∀ ι, (ωB (e ι)).X ⊆ sh.fine.ef ⁻¹' Y → ∀ f (y : Bp A) (z : Bp sh.fine),
    sh.fine.ef z.1 = A.ef y.1 → y.1 ∈ enl (ωA ι).first.1 ((ωA ι).first.2 + 5) →
      κ₂.blk ΦA.U (π₂ (KB (e ι) ΦB f) - KA ι ΦA (π₁ f)) y ≤
        ε * b ι * vectorBlockSpacing A y.1 ^ p *
          ∑ y' : Bp sh.fine with y'.1 ∈ enl (ωB (e ι)).last.1 ((ωB (e ι)).last.2 + 5),
            Real.exp (-(δ * (ωB (e ι)).dist z.1 y'.1)) * κ₁.blk ΦB.U f y'

/-- **Two families of walk terms are `(ε, δ)`-close at a pair of quadruples** on `Y` (Supplement
`def:two-run-families`): for some matching of the index sets, and some numbers `b'_ι` with (W3) for
the constant `B`. -/
def AreCloseFamiliesAt (κ₁ : ObjKind (N := N) (S := sh.fine) F₁)
    (κ₂ : ObjKind (N := N) (S := A) E₂) (π₁ : F₁ → E₁) (π₂ : F₂ → E₂)
    (Y : Set (Tor (ellT A.L A.mT))) (ωA : IA → RWalk hD RW) (KA : IA → Quad A N → E₁ →L[ℂ] E₂)
    (ωB : IB → RWalk hD' RW') (KB : IB → Quad sh.fine N → F₁ →L[ℂ] F₂) (ΦA : Quad A N)
    (ΦB : Quad sh.fine N) (p : ℤ) (B ε δ : ℝ) : Prop :=
  ∃ e b, HasDefectBounds sh κ₁ κ₂ π₁ π₂ Y ωA KA ωB KB ΦA ΦB p B ε δ e b

variable {sh} in
/-- The first cubes of the same walk are the same cube. -/
theorem IsSameWalk.first {ω : RWalk hD RW} {ω' : RWalk hD' RW'} (h : IsSameWalk sh ω ω') :
    IsSameCube sh ω.first.1 ω'.first.1 := by
  have key {l : List (Cube A hM hR × ℕ)} {l' : List (Cube sh.fine hM' hR' × ℕ)}
      (h : List.Forall₂ (fun c c' ↦ IsSameCube sh c.1 c'.1 ∧ c'.2 = c.2) l l') (hl : l ≠ [])
      (hl' : l' ≠ []) : IsSameCube sh (l.head hl).1 (l'.head hl').1 := by
    cases h with
    | nil => exact absurd rfl hl
    | cons h₁ _ => exact h₁.1
  exact key h ω.ne ω'.ne

/-! ### The parameters of the walks -/

section WalkParam

omit hM hR hM' hR' in
/-- **The cubes of the parameters are those of run A**: `L^m a^B_{n+1} = L^m a^A_n`. -/
theorem piSide_fine_succ (m n : ℕ) :
    piSide (S := sh.fine) m (n + 1) = piSide (S := A) m n := by
  rw [piSide_eq_sp, piSide_eq_sp]
  exact A.sp_shift (m + n)

omit hM hR hM' hR' in
/-- The set `σ₀` is the same for the two runs. -/
theorem paramCubes_fine_succ (m n : ℕ) (Yc : Set (Tor (ellT A.L A.mT))) :
    paramCubes (S := sh.fine) m (n + 1) Yc = paramCubes (S := A) m n Yc := by
  unfold paramCubes
  rw [piSide_fine_succ]

variable {sh}

theorem IsSameCube.mem_enl_iff {q : Cube A hM hR} {q' : Cube sh.fine hM' hR'}
    (h : IsSameCube sh q q') (r : ℕ) (y : Site (SequenceAverages.N0 sh.fine)) :
    y ∈ enl q' r ↔
      dist (sh.fine.ef y) (cubeC (S := A) hM hR (q := q)) ≤ ((r : ℝ) + 1) * sM A q.1 := by
  have hs : sM sh.fine q'.1 = sM A q.1 := by
    rw [h.1]
    exact congrArg (((A.L ^ A.mM : ℕ) : ℝ) * ·) (A.sp_shift q.1)
  change dist _ (cubeC (S := sh.fine) hM' hR' (q := q')) ≤ ((r : ℝ) + 1) * sM sh.fine q'.1 ↔ _
  rw [hs, h.2]

/-- **The incidence of a cube of the parameters and a cube of a walk** is the same for the sites of
the two runs. -/
theorem IsSameCube.exists_mem_cell_iff {q : Cube A hM hR} {q' : Cube sh.fine hM' hR'}
    (h : IsSameCube sh q q') (r : ℕ) {m n : ℕ} {c : Tor (ellT A.L A.mT)}
    (hc : c ∈ Lat (ellT A.L A.mT) (piSide (S := A) m n)) :
    (∃ y ∈ enl q' r, sh.fine.ef y ∈ cell (piSide (S := A) m n) c) ↔
      ∃ x ∈ enl q r, A.ef x ∈ cell (piSide (S := A) m n) c := by
  constructor
  · rintro ⟨y, hy, hyc⟩
    obtain ⟨x, hx⟩ := sh.exists_dist_ef_lt y
    exact ⟨x, (isCellBall_enl q r).dist_le hx ((h.mem_enl_iff r y).1 hy),
      (isCellBall_cell hc).dist_le hx hyc⟩
  · rintro ⟨x, hx, hxc⟩
    obtain ⟨y, hy⟩ := sh.exists_fine_ef_eq x
    exact ⟨y, (h.mem_enl_iff r y).2 (hy ▸ hx), hy ▸ hxc⟩

private theorem exists_of_forall₂ {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') {a : α} (ha : a ∈ l) : ∃ b ∈ l', R a b := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  exact ⟨l'[i]'(h.length_eq ▸ hi), List.getElem_mem _, h.get hi _⟩

/-- The cubes of the parameters which meet the same walk are the same for the two runs. -/
theorem IsSameWalk.meetCells_eq {ω : RWalk hD RW} {ω' : RWalk hD' RW'} (h : IsSameWalk sh ω ω')
    (m n : ℕ) (Yc : Set (Tor (ellT A.L A.mT))) :
    meetCells (S := sh.fine) m (n + 1) Yc ω' = meetCells (S := A) m n Yc ω := by
  have hX (c : Tor (ellT A.L A.mT)) (hc : c ∈ Lat (ellT A.L A.mT) (piSide (S := A) m n)) :
      (∃ y ∈ ω'.X, sh.fine.ef y ∈ cell (piSide (S := A) m n) c) ↔
        ∃ x ∈ ω.X, A.ef x ∈ cell (piSide (S := A) m n) c := by
    simp only [RWalk.X, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨y, ⟨b, hb, hy⟩, hyc⟩
      obtain ⟨a, ha, hab, hr⟩ := exists_of_forall₂ h.flip hb
      obtain ⟨x, hx, hxc⟩ := (hab.exists_mem_cell_iff _ hc).1 ⟨y, hr ▸ hy, hyc⟩
      exact ⟨x, ⟨a, ha, hx⟩, hxc⟩
    · rintro ⟨x, ⟨a, ha, hx⟩, hxc⟩
      obtain ⟨b, hb, hab, hr⟩ := exists_of_forall₂ h ha
      obtain ⟨y, hy, hyc⟩ := (hab.exists_mem_cell_iff _ hc).2 ⟨x, hx, hxc⟩
      exact ⟨y, ⟨b, hb, hr ▸ hy⟩, hyc⟩
  ext c
  simp only [meetCells, Set.mem_ofPred_eq, paramCubes_fine_succ, piSide_fine_succ]
  exact and_congr_right fun hc ↦ hX c hc.1

/-- **The parameters `s_ω` of the same walk in the two runs agree** (Supplement
`lem:two-run-parameter-operators`: "the walks have the same parameters"). -/
theorem IsSameWalk.walkParam_eq {ω : RWalk hD RW} {ω' : RWalk hD' RW'} (h : IsSameWalk sh ω ω')
    (m n : ℕ) (Yc : Set (Tor (ellT A.L A.mT))) (s : Tor (ellT A.L A.mT) → ℂ) :
    walkParam (S := sh.fine) m (n + 1) Yc s ω' = walkParam (S := A) m n Yc s ω := by
  exact congrArg (fun C : Set (Tor (ellT A.L A.mT)) ↦ ∏ᶠ c ∈ C, s c) (h.meetCells_eq m n Yc)

/-- **The difference of the operators with parameters is the sum of the defects** (Supplement, the
proof of `lem:two-run-parameter-operators`): if the series of the two runs converge at `f`, then
`Π K^B(s) f - K^A(s) Π f = Σ_ι s_ι (Π K^B_ι - K^A_ι Π) f`, and this series converges. -/
theorem HasDefectBounds.hasSum_defect [FiniteDimensional ℂ F₂]
    {κ₁ : ObjKind (N := N) (S := sh.fine) F₁} {κ₂ : ObjKind (N := N) (S := A) E₂} {π₁ : F₁ → E₁}
    {π₂ : F₂ →ₗ[ℂ] E₂}
    {Y : Set (Tor (ellT A.L A.mT))} {ωA : IA → RWalk hD RW} {KA : IA → Quad A N → E₁ →L[ℂ] E₂}
    {ωB : IB → RWalk hD' RW'} {KB : IB → Quad sh.fine N → F₁ →L[ℂ] F₂} {ΦA : Quad A N}
    {ΦB : Quad sh.fine N} {p : ℤ} {B ε δ : ℝ} {e : IA ≃ IB} {b : IA → ℝ}
    (h : HasDefectBounds sh κ₁ κ₂ π₁ π₂ Y ωA KA ωB KB ΦA ΦB p B ε δ e b) {m n : ℕ}
    {Yc : Set (Tor (ellT A.L A.mT))} {s : Tor (ellT A.L A.mT) → ℂ} {f : F₁}
    (hB : Summable fun i ↦ walkParam (S := sh.fine) m (n + 1) Yc s (ωB i) • KB i ΦB f)
    (hA : Summable fun i ↦ walkParam (S := A) m n Yc s (ωA i) • KA i ΦA (π₁ f)) :
    HasSum (fun ι ↦ walkParam (S := A) m n Yc s (ωA ι) • (π₂ (KB (e ι) ΦB f) - KA ι ΦA (π₁ f)))
      (π₂ (opParam (S := sh.fine) m (n + 1) Yc ωB KB s ΦB f) -
        opParam (S := A) m n Yc ωA KA s ΦA (π₁ f)) := by
  have hB' := (e.hasSum_iff.2 hB.hasSum).map π₂.toAddMonoidHom
    (LinearMap.continuous_of_finiteDimensional π₂)
  refine (hB'.sub hA.hasSum).congr_fun fun ι ↦ ?_
  simp only [Function.comp_apply, LinearMap.toAddMonoidHom_coe, map_smul, smul_sub,
    (h.walk ι).walkParam_eq m n Yc s]

end WalkParam

end Close

end WilsonLoop
end CoreLean
