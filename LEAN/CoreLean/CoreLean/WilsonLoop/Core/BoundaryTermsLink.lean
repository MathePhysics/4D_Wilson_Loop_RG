module

public import CoreLean.WilsonLoop.Core.RPartLink

@[expose] public section

/-!
# The boundary and relic terms of a density on the lattice of the sequence of a step

The membership theorems for boundary and relic terms (`cor:boundary-membership`: `BoundaryRead.guardedFam`, `BoundaryRead.guardedFam_relic`) are stated
for families on the lattice of upstream's sequence, whose size is the size of the lattice of the density, written differently. The terms of a density
(Core, `BALABAN_CORE.tex`, `def:density`(iii)) are carried there with the sets they read.

* `BoundaryGeometry.castGrid`, `BoundaryFamily.castGrid`: the sets and the family; `BoundaryFamily.castGrid_support`, `castGrid_spec`: the supports, the
  domains, and the values.
* `BoundaryFamily.IsBounded.castGrid`, `BoundaryFamily.IsRelicTerm.castGrid`: the properties of `def:other-terms`(ii), (iii).
* `TermAction.bFam`, `TermAction.boundaryPart_eq_sum`, `TermAction.relicPart_eq_sum`: the boundary part and the relic part of the action as the sums of
  the transported terms.
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages RetainedGauge RetainedSmallField Cubes Blocks

variable {N : ℕ}

section Generic

variable {n n' : ℕ} [NeZero n] [NeZero n'] {π : CubeGrid n} {G : GaugeGroup N} {j : ℕ} {P : Type*}

/-- The sets which the boundary terms read, on a lattice whose size is written differently. -/
def BoundaryGeometry.castGrid (geo : BoundaryGeometry π) (e : n = n') (π' : CubeGrid n') (hs : π'.side = π.side) : BoundaryGeometry π' := by
  subst e
  exact (CubeGrid.eq_of_side hs).symm ▸ geo

/-- A family of boundary terms on a lattice whose size is written differently. -/
def BoundaryFamily.castGrid (B : BoundaryFamily N π j P) (e : n = n') (π' : CubeGrid n') (hs : π'.side = π.side) : BoundaryFamily N π' j P := by
  subst e
  exact (CubeGrid.eq_of_side hs).symm ▸ B

/-- **The same set of cubes** of two grids of lattices of the same size, read off the sites. -/
def SameCubes (e : n = n') (π' : CubeGrid n') (X : Finset π.Idx) (X' : Finset π'.Idx) : Prop :=
  ∀ x : Site n, π'.cubeOf (x.cast e) ∈ X' ↔ π.cubeOf x ∈ X

theorem SameCubes.eq {π : CubeGrid n} {X X' : Finset π.Idx} (h : SameCubes rfl π X X') : X' = X := by
  ext c
  have h1 := h (π.centre c)
  rw [Site.cast_rfl, π.cubeOf_centre c] at h1
  exact h1

/-- The arguments of a boundary term on the original lattice, from those on the transported one. -/
def pullArgs (e : n = n') {Y : Finset (Site n)} {Y' : Finset (Site n')} (hY : ∀ x ∈ Y, x.cast e ∈ Y')
    (t : PairOn N Y' × (Site n' → (Matrix (Fin N) (Fin N) ℂ)ˣ) × (Fin j → Form1 N n')) :
    PairOn N Y × (Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) × (Fin j → Form1 N n) :=
  have hb : ∀ b : bondsIn Y, (b.1.1, b.1.2.cast e) ∈ bondsIn Y' := fun b =>
    mem_bondsIn.2 ⟨hY _ (mem_bondsIn.1 b.2).1, by rw [← Site.cast_add_unit]; exact hY _ (mem_bondsIn.1 b.2).2⟩
  (⟨fun b => t.1.U ⟨(b.1.1, b.1.2.cast e), hb b⟩, fun b => t.1.J ⟨(b.1.1, b.1.2.cast e), hb b⟩⟩,
    fun x => t.2.1 (x.cast e), fun i μ x => t.2.2 i μ (x.cast e))

/-- The support of a transported term is the transported support. -/
theorem BoundaryFamily.castGrid_support (B : BoundaryFamily N π j P) (e : n = n') (π' : CubeGrid n') (hs : π'.side = π.side) {X : Finset π.Idx}
    {X' : Finset π'.Idx} (hX : SameCubes e π' X X') (x : Site n) : x.cast e ∈ (B.castGrid e π' hs).support X' ↔ x ∈ B.support X := by
  subst e
  obtain rfl := CubeGrid.eq_of_side hs
  obtain rfl := hX.eq
  exact Iff.rfl

/-- **The terms of the transported family** at transported arguments: the domain, the value, the linear size, and what the term depends on. -/
theorem BoundaryFamily.castGrid_spec (B : BoundaryFamily N π j P) (e : n = n') (π' : CubeGrid n') (hs : π'.side = π.side) {X : Finset π.Idx}
    {X' : Finset π'.Idx} (hX : SameCubes e π' X X') :
    (∀ (F : ScaleForms N n) (p : P) (t : PairOn N ((B.castGrid e π' hs).support X') × (Site n' → (Matrix (Fin N) (Fin N) ℂ)ˣ) × (Fin j → Form1 N n')),
      (t ∈ (B.castGrid e π' hs).domain X' (fun i => Form1.cast e (F i)) p ↔
        pullArgs e (fun x hx => (B.castGrid_support e π' hs hX x).2 hx) t ∈ B.domain X F p) ∧
      B.castGrid e π' hs X' t.1 (fun i => Form1.cast e (F i)) p t.2.1 t.2.2 =
        B X (pullArgs e (fun x hx => (B.castGrid_support e π' hs hX x).2 hx) t).1 F p
          (pullArgs e (fun x hx => (B.castGrid_support e π' hs hX x).2 hx) t).2.1
          (pullArgs e (fun x hx => (B.castGrid_support e π' hs hX x).2 hx) t).2.2) ∧
      π'.linSize X' = π.linSize X ∧ (X' ∈ domains π'.num ↔ X ∈ domains π.num) := by
  subst e
  obtain rfl := CubeGrid.eq_of_side hs
  obtain rfl := hX.eq
  exact ⟨fun F p t => ⟨Iff.rfl, rfl⟩, rfl, Iff.rfl⟩

/-- **The properties of the transported family of boundary terms.** The class of domains, the sequence of domains, and the bonds are the transported ones. -/
theorem BoundaryFamily.IsBounded.castGrid {B : BoundaryFamily N π j P} {𝒟 : Set (Finset π.Idx)} {𝔘 : (X : Finset π.Idx) → Set (PairOn N (B.support X))}
    {Ω : ℕ → Finset (Site n)} {ρ : BoundaryRadii} {geo : BoundaryGeometry π} {Sb : ℕ → Set (Fin 4 × Site n)} {B₀ κ : ℝ}
    {adm : Finset π.Idx → Set (Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ)} (hB : B.IsBounded G 𝒟 𝔘 Ω ρ geo Sb adm B₀ κ) (e : n = n') (π' : CubeGrid n') (hs : π'.side = π.side) {𝒟' : Set (Finset π'.Idx)}
    (h𝒟 : ∀ X X', SameCubes (π := π) e π' X X' → (X' ∈ 𝒟' ↔ X ∈ 𝒟)) {Ω' : ℕ → Finset (Site n')} (hΩ : ∀ i x, x.cast e ∈ Ω' i ↔ x ∈ Ω i)
    {Sb' : ℕ → Set (Fin 4 × Site n')} (hSb : ∀ i μ x, (μ, x.cast e) ∈ Sb' i ↔ (μ, x) ∈ Sb i)
    {adm' : Finset π'.Idx → Set (Site n' → (Matrix (Fin N) (Fin N) ℂ)ˣ)}
    (hadm : ∀ X X', SameCubes (π := π) e π' X X' → ∀ r, r ∈ adm' X' ↔ (fun x : Site n => r (x.cast e)) ∈ adm X) :
    ∃ 𝔘' : (X : Finset π'.Idx) → Set (PairOn N ((B.castGrid e π' hs).support X)),
      (B.castGrid e π' hs).IsBounded G 𝒟' 𝔘' Ω' ρ (geo.castGrid e π' hs) Sb' adm' B₀ κ := by
  subst e
  obtain rfl := CubeGrid.eq_of_side hs
  obtain rfl : 𝒟' = 𝒟 := Set.ext fun X => h𝒟 X X fun _ => Iff.rfl
  obtain rfl : Ω' = Ω := funext fun i => Finset.ext fun x => hΩ i x
  obtain rfl : Sb' = Sb := funext fun i => Set.ext fun b => hSb i b.1 b.2
  obtain rfl : adm' = adm := funext fun X => Set.ext fun r => hadm X X (fun _ => Iff.rfl) r
  exact ⟨𝔘, hB⟩

/-- **The properties of the transported relic term.** Its families are those whose pull-back is a family of the term. -/
theorem BoundaryFamily.IsRelicTerm.castGrid {B : BoundaryFamily N π j P} {cube : π.Idx} {𝔘 : (X : Finset π.Idx) → Set (PairOn N (B.support X))}
    {Ω : ℕ → Finset (Site n)} {ρ : BoundaryRadii} {geo : BoundaryGeometry π} {Sb : ℕ → Set (Fin 4 × Site n)}
    {𝒜 : Set (PolydiscFamily (PairOn N (B.support {cube}) × (Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) × (Fin j → Form1 N n)))} {B₀ 𝒩 : ℝ}
    {anchors : Finset (Site n)} {θa : ℝ} (hB : B.IsRelicTerm G cube 𝔘 Ω ρ geo Sb 𝒜 B₀ 𝒩 anchors θa) (e : n = n') (π' : CubeGrid n')
    (hs : π'.side = π.side) {cube' : π'.Idx} (hcube : SameCubes e π' {cube} {cube'}) {Ω' : ℕ → Finset (Site n')}
    (hΩ : ∀ i x, x.cast e ∈ Ω' i ↔ x ∈ Ω i) {Sb' : ℕ → Set (Fin 4 × Site n')} (hSb : ∀ i μ x, (μ, x.cast e) ∈ Sb' i ↔ (μ, x) ∈ Sb i)
    {anchors' : Finset (Site n')} (hanch : ∀ x, x.cast e ∈ anchors' ↔ x ∈ anchors) :
    ∃ 𝔘' : (X : Finset π'.Idx) → Set (PairOn N ((B.castGrid e π' hs).support X)),
      (B.castGrid e π' hs).IsRelicTerm G cube' 𝔘' Ω' ρ (geo.castGrid e π' hs) Sb'
        {φ | φ.map (pullArgs e fun x hx => (B.castGrid_support e π' hs hcube x).2 hx) ∈ 𝒜} B₀ 𝒩 anchors' θa := by
  subst e
  obtain rfl := CubeGrid.eq_of_side hs
  obtain rfl : cube' = cube := Finset.singleton_injective hcube.eq
  obtain rfl : Ω' = Ω := funext fun i => Finset.ext fun x => hΩ i x
  obtain rfl : Sb' = Sb := funext fun i => Set.ext fun b => hSb i b.1 b.2
  obtain rfl : anchors' = anchors := Finset.ext fun x => hanch x
  exact ⟨𝔘, hB⟩

end Generic

/-! ### The boundary part of the action -/

namespace TermAction

variable {C : CubeSystem} {P : Type*} (T : TermAction N C P) {n : ℕ} (ℓ : Label C n) {R₀ : ℕ} [NeZero R₀]
  (D : DomainSeq C.toScales C.eM C.eM_le_mT R₀) (hn : n ≤ D.toSeqDom.k)

/-- The cubes of the grid `π_j` of the density are those of the grid of the sequence. -/
theorem sameCubes_grid (i : FinerIdx hn) :
    SameCubes (π := C.pi i.1 ((Nat.lt_succ_iff.1 i.1.2).trans hn)) D.size_eq_N0 (FinerIdx.grid hn i.1) i.2 i.2 := fun x =>
  iff_of_eq (congrArg (· ∈ i.2) (cubeOf_stepGrid D ((Nat.lt_succ_iff.1 i.1.2).trans hn) x))

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The value of a transported term**, for any family of boundary terms on the grid of a scale `j ≤ n`, at the pair of a transported configuration with
its current, at the transported fluctuation fields and boundary fields, and at the rotation `1`. -/
theorem castGrid_apply (a : ℂ) (i : FinerIdx hn) (B : BoundaryFamily N (C.pi i.1 ((Nat.lt_succ_iff.1 i.1.2).trans hn)) i.1 P) (U : Config N C.size)
    (F : ScaleForms N C.size) (p : P) (h : ScaleForms N C.size) :
    B.castGrid D.size_eq_N0 (FinerIdx.grid hn i.1) rfl i.2 (pairRestrict _ (U.cast D.size_eq_N0, current a hG (U.cast D.size_eq_N0)))
        (fun l => Form1.cast D.size_eq_N0 (F l)) p 1 (fun l => Form1.cast D.size_eq_N0 (h (l + 1))) =
      B i.2 (PairOn.ofCurrent a hG _ U) F p 1 fun l => h (l + 1) := by
  rw [← form1_cast_current a hG D.size_eq_N0 U]
  have h1 := ((B.castGrid_spec D.size_eq_N0 (FinerIdx.grid hn i.1) rfl (sameCubes_grid D hn i)).1 F p
    (pairRestrict _ (U.cast D.size_eq_N0, Form1.cast D.size_eq_N0 (current a hG U)), 1, fun l => Form1.cast D.size_eq_N0 (h (l + 1)))).2
  refine h1.trans ?_
  have key : ∀ {m : ℕ} (e : C.size = m) (A : Form1 N C.size) μ x, Form1.cast e A μ (x.cast e) = A μ x := by rintro _ rfl A μ x; rfl
  have key' : ∀ {m : ℕ} (e : C.size = m) μ (x : Site C.size), U.cast e μ (x.cast e) = U μ x := by rintro _ rfl μ x; rfl
  unfold pullArgs
  congr 1
  · exact congrArg₂ PairOn.mk (funext fun b => key' _ _ _) (funext fun b => key _ _ _ _)
  · exact funext fun l => funext fun μ => funext fun x => key _ _ _ _

/-- The family of boundary terms of the scale `j` on the lattice of the sequence of the step. -/
def bFam (i : FinerIdx hn) : BoundaryFamily N (FinerIdx.grid hn i.1) i.1 P :=
  (T.B i.1 ((Nat.lt_succ_iff.1 i.1.2).trans hn)).castGrid D.size_eq_N0 (FinerIdx.grid hn i.1) rfl

/-- **The boundary part of the action** is the sum of the transported terms over the scales and the boundary domains of the label. -/
theorem boundaryPart_eq_sum (a : ℂ) (U : Config N C.size) (F : ScaleForms N C.size) (p : P) (h : ScaleForms N C.size) :
    T.boundaryPart ℓ a hG U F p h = ∑ j : Fin n, ∑ X ∈ ℓ.boundaryDomains j,
      T.bFam D hn ⟨j.succ, X⟩ X (pairRestrict _ (U.cast D.size_eq_N0, current a hG (U.cast D.size_eq_N0))) (fun l => Form1.cast D.size_eq_N0 (F l)) p 1
        fun l => Form1.cast D.size_eq_N0 (h (l + 1)) :=
  Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun X _ => (castGrid_apply D hn hG a ⟨j.succ, X⟩ _ U F p h).symm

/-- The index of the relic term of a region `(X, m)`: the scale `m` and its marked cube. -/
def relicIdx (hn : n ≤ D.toSeqDom.k) (r : {r // r ∈ ℓ.relics}) : FinerIdx hn :=
  ⟨⟨r.1.1, Nat.lt_succ_of_le (ℓ.relic_scale r.1 r.2).2⟩, {(T.relic r.1 (ℓ.relic_scale_le_k r.2)).cube}⟩

/-- **The relic part of the action** is the sum of the transported relic terms at their marked cubes. -/
theorem relicPart_eq_sum (a : ℂ) (U : Config N C.size) (F : ScaleForms N C.size) (p : P) (h : ScaleForms N C.size) :
    T.relicPart ℓ a hG U F p h = ∑ r ∈ ℓ.relics.attach,
      ((T.relic r.1 (ℓ.relic_scale_le_k r.2)).term.castGrid D.size_eq_N0 (FinerIdx.grid hn (T.relicIdx ℓ D hn r).1) rfl) (T.relicIdx ℓ D hn r).2
        (pairRestrict _ (U.cast D.size_eq_N0, current a hG (U.cast D.size_eq_N0))) (fun l => Form1.cast D.size_eq_N0 (F l)) p 1
        fun l => Form1.cast D.size_eq_N0 (h (l + 1)) :=
  Finset.sum_congr rfl fun r _ => (castGrid_apply D hn hG a (T.relicIdx ℓ D hn r) _ U F p h).symm

end TermAction

end CoreLean.WilsonLoop

end
