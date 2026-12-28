module

public import CoreLean.SA1c
public import CoreLean.DT2
public import Mathlib.MeasureTheory.Integral.TorusIntegral

@[expose] public section

/-! # The bounds of a field on a domain read the field on the bonds of the domain

BALABAN_CORE.tex, Definition `def:constituents`(i): `𝖪_𝔠` is formed with "the restriction of `𝓗` to the bonds of `X`".
The bounds `eq:direct-field` of Corollary `cor:direct-terms` (`FieldBounds`) are formed on `X`: `‖𝓗‖_∞` over the bonds
of `X`, `‖∇_𝐔𝓗‖_∞` over the plaquettes of `X`, and the Hölder quotients of `∇_𝐔𝓗` over the pairs whose box lies in
`X`. Each reads `𝓗` on the bonds of `X` only: a component `(∇_𝐔𝓗)_{μν}(x) = a⁻¹(Ad_{𝐔(x,x+e_μ)}𝓗_ν(x + e_μ) − 𝓗_ν(x))`
reads the bonds `(x, ν)` and `(x + e_μ, ν)` of the plaquette of `x`, and the corners of the plaquettes of `x` and `x'`
lie in the box of the pair (`corner_mem_pairBox_left`, `corner_mem_pairBox_right`, for `2(L^j + 2) < N₀`). So the
bounds of `𝓗` and of its restriction to the bonds of `X` are the same (`FieldBounds.congr`).
* `mem_pairBox_of'`, `corner_mem_pairBox_left`, `corner_mem_pairBox_right`, `sup1On_congr`, `supGradOn_congr`,
  `holderGradOn_congr`, `FieldBounds.congr`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete

variable {N : ℕ} [NeZero N] (S : SeqDom)

omit [NeZero N] in
/-- **The sites of the box of a pair**, with the offsets. -/
theorem mem_pairBox_of' {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty) {x x' p : Site (SequenceAverages.N0 S)}
    (hbet : ∀ ν, min 0 (x' ν - x ν).valMinAbs + O.inf' hO (fun o => o ν) ≤ (p ν - x ν).valMinAbs ∧
      (p ν - x ν).valMinAbs ≤ max 0 (x' ν - x ν).valMinAbs + O.sup' hO (fun o => o ν)) :
    S.ef p ∈ pairBox S O hO x x' := by
  set Y : Fin 4 → ℤ := fun ν => ((x ν).val : ℤ) + (p ν - x ν).valMinAbs with hY
  have hproj : WalkFamilies.projZ S Y = p := by
    funext ν
    simp only [WalkFamilies.projZ, hY]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  have ha := a0_pos S
  simp only [pairBox, mem_ofPred_eq]
  refine ⟨fun ν => a0 S * (Y ν : ℝ), fun ν => ⟨?_, ?_⟩, ?_⟩
  · apply mul_le_mul_of_nonneg_left _ ha.le
    have h1' : ((min 0 (x' ν - x ν).valMinAbs + O.inf' hO (fun o => o ν) : ℤ) : ℝ) ≤
        (((p ν - x ν).valMinAbs : ℤ) : ℝ) := by exact_mod_cast (hbet ν).1
    simp only [hY]; push_cast at h1' ⊢; linarith only [h1']
  · apply mul_le_mul_of_nonneg_left _ ha.le
    have h1' : (((p ν - x ν).valMinAbs : ℤ) : ℝ) ≤
        ((max 0 (x' ν - x ν).valMinAbs + O.sup' hO (fun o => o ν) : ℤ) : ℝ) := by exact_mod_cast (hbet ν).2
    simp only [hY]; push_cast at h1' ⊢; linarith only [h1']
  · funext ν
    rw [← hproj, WalkFamilies.ef_proj]
    simp only [a0]
    ring_nf

/-- The site `x + o` for an integer offset `o`. -/
def offSite (x : Site (SequenceAverages.N0 S)) (o : Fin 4 → ℤ) : Site (SequenceAverages.N0 S) :=
  x + fun κ => ((o κ : ℤ) : ZMod (SequenceAverages.N0 S))

omit [NeZero N] in
/-- **The corners of the cell of `x` lie in the box of the pair `(x, x')`.** -/
theorem corner_mem_pairBox_left {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty) {o : Fin 4 → ℤ} (ho : o ∈ O)
    (hor : ∀ κ, 0 ≤ o κ ∧ o κ ≤ 2) (hN : 4 < SequenceAverages.N0 S) (x x' : Site (SequenceAverages.N0 S)) :
    S.ef (offSite S x o) ∈ pairBox S O hO x x' := by
  refine mem_pairBox_of' S hO fun ν => ?_
  have e : offSite S x o ν - x ν = ((o ν : ℤ) : ZMod (SequenceAverages.N0 S)) := by
    simp only [offSite, Pi.add_apply]; ring
  rw [e, Blocks.valMinAbs_intCast (by have := hor ν; omega) (by have := hor ν; omega)]
  have h1 : O.inf' hO (fun o => o ν) ≤ o ν := Finset.inf'_le (fun o : Fin 4 → ℤ => o ν) ho
  have h2 : o ν ≤ O.sup' hO (fun o => o ν) := Finset.le_sup' (fun o : Fin 4 → ℤ => o ν) ho
  constructor
  · have := min_le_left 0 (x' ν - x ν).valMinAbs; linarith
  · have := le_max_left 0 (x' ν - x ν).valMinAbs; linarith

omit [NeZero N] in
/-- **The corners of the cell of `x'` lie in the box of the pair `(x, x')`**, for `2(|x − x'|₁ + 2) < N₀`. -/
theorem corner_mem_pairBox_right {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty) {o : Fin 4 → ℤ} (ho : o ∈ O)
    (hor : ∀ κ, 0 ≤ o κ ∧ o κ ≤ 2) (x x' : Site (SequenceAverages.N0 S))
    (hN : 2 * (Blocks.d1 x x' + 2) < SequenceAverages.N0 S) :
    S.ef (offSite S x' o) ∈ pairBox S O hO x x' := by
  refine mem_pairBox_of' S hO fun ν => ?_
  set d := (x' ν - x ν).valMinAbs with hd
  have hdd : d.natAbs ≤ Blocks.d1 x x' := by
    have h1 := Blocks.cd_le_d1 x' x ν
    rw [Transports.d1_comm x' x] at h1
    exact h1
  have e : offSite S x' o ν - x ν = ((d + o ν : ℤ) : ZMod (SequenceAverages.N0 S)) := by
    simp only [offSite, Pi.add_apply, hd]
    push_cast
    ring
  have hor' := hor ν
  rw [e, Blocks.valMinAbs_intCast (by omega) (by omega)]
  have h1 : O.inf' hO (fun o => o ν) ≤ o ν := Finset.inf'_le (fun o : Fin 4 → ℤ => o ν) ho
  have h2 : o ν ≤ O.sup' hO (fun o => o ν) := Finset.le_sup' (fun o : Fin 4 → ℤ => o ν) ho
  constructor
  · have := min_le_right 0 d; linarith
  · have := le_max_right 0 d; linarith

omit [NeZero N] in
theorem offSite_single (x : Site (SequenceAverages.N0 S)) (μ : Fin 4) :
    offSite S x (Pi.single μ 1) = x + unit (SequenceAverages.N0 S) μ := by
  funext κ
  simp only [offSite, Pi.add_apply]
  congr 1
  by_cases h : κ = μ
  · subst h; simp [unit]
  · simp [unit, Pi.single_eq_of_ne h]

omit [NeZero N] in
theorem offSite_zero (x : Site (SequenceAverages.N0 S)) : offSite S x 0 = x := by
  funext κ
  simp [offSite]

omit [NeZero N] in
theorem offSite_add (x : Site (SequenceAverages.N0 S)) (o o' : Fin 4 → ℤ) :
    offSite S x (o + o') = offSite S (offSite S x o) o' := by
  funext κ
  simp only [offSite, Pi.add_apply]
  push_cast
  ring

omit [NeZero N] in
theorem offSite_single_add (x : Site (SequenceAverages.N0 S)) (μ ν : Fin 4) :
    offSite S x (Pi.single μ 1 + Pi.single ν 1) = x + unit (SequenceAverages.N0 S) μ + unit (SequenceAverages.N0 S) ν := by
  rw [offSite_add, offSite_single, offSite_single]

omit [NeZero N] in
theorem squareOffsets_range (μ ν : Fin 4) : ∀ o ∈ squareOffsets μ ν, ∀ κ, 0 ≤ o κ ∧ o κ ≤ 2 := by
  intro o ho κ
  simp only [squareOffsets, Finset.mem_insert, Finset.mem_singleton] at ho
  rcases ho with rfl | rfl | rfl | rfl <;>
    simp only [Pi.add_apply, Pi.zero_apply, Pi.single_apply] <;> (try split_ifs) <;> omega

/-- **The corners of the plaquettes of a pair whose box lies in `X`**: the bonds `(x, ν)`, `(x + e_μ, ν)` and their
counterparts at `x'` are bonds of `X`. -/
theorem pair_bonds_of_box {X : Set (Tor (ellT S.L S.mT))} {μ ν : Fin 4} {x x' : Site (SequenceAverages.N0 S)}
    (hP : pairBox S (squareOffsets μ ν) (squareOffsets_nonempty μ ν) x x' ⊆ X)
    (hN : 2 * (Blocks.d1 x x' + 2) < SequenceAverages.N0 S) :
    (x ∈ bondsOf (fineSet S X) ν ∧ x + unit _ μ ∈ bondsOf (fineSet S X) ν) ∧
      (x' ∈ bondsOf (fineSet S X) ν ∧ x' + unit _ μ ∈ bondsOf (fineSet S X) ν) := by
  have hN4 : 4 < SequenceAverages.N0 S := by omega
  have hr := squareOffsets_range μ ν
  have m0 : (0 : Fin 4 → ℤ) ∈ squareOffsets μ ν := by simp [squareOffsets]
  have mμ : Pi.single μ 1 ∈ squareOffsets μ ν := by simp [squareOffsets]
  have mν : Pi.single ν 1 ∈ squareOffsets μ ν := by simp [squareOffsets]
  have mμν : Pi.single μ 1 + Pi.single ν 1 ∈ squareOffsets μ ν := by simp [squareOffsets]
  have L := fun o (ho : o ∈ squareOffsets μ ν) =>
    hP (corner_mem_pairBox_left S (squareOffsets_nonempty μ ν) ho (hr o ho) hN4 x x')
  have R := fun o (ho : o ∈ squareOffsets μ ν) =>
    hP (corner_mem_pairBox_right S (squareOffsets_nonempty μ ν) ho (hr o ho) x x' hN)
  have l0 := L 0 m0; have lμ := L _ mμ; have lν := L _ mν; have lμν := L _ mμν
  have r0 := R 0 m0; have rμ := R _ mμ; have rν := R _ mν; have rμν := R _ mμν
  rw [offSite_zero] at l0 r0
  rw [offSite_single] at lμ lν rμ rν
  rw [offSite_single_add] at lμν rμν
  exact ⟨⟨⟨l0, lν⟩, ⟨lμ, lμν⟩⟩, ⟨⟨r0, rν⟩, ⟨rμ, rμν⟩⟩⟩

omit [NeZero N] in
theorem gradU_congr {U : Config N (SequenceAverages.N0 S)} {A A' : Form1 N (SequenceAverages.N0 S)} {μ ν : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (h1 : A ν x = A' ν x) (h2 : A ν (x + unit _ μ) = A' ν (x + unit _ μ)) :
    Transports.gradU (aC S) U A (μ, ν) x = Transports.gradU (aC S) U A' (μ, ν) x := by
  simp only [Transports.gradU, Dfw, h1, h2]

variable {S}

theorem sup1On_congr {X : Set (Tor (ellT S.L S.mT))} {H H' : Form1 N (SequenceAverages.N0 S)}
    (hHH : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → H μ x = H' μ x) : sup1On S X H = sup1On S X H' := by
  unfold sup1On supOn
  congr 1
  exact Set.image_congr fun q hq => by rw [hHH q.1 q.2 hq]

theorem supGradOn_congr {X : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
    {H H' : Form1 N (SequenceAverages.N0 S)} (hHH : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → H μ x = H' μ x) :
    supGradOn S X U H = supGradOn S X U H' := by
  unfold supGradOn supOn
  refine congrArg sSup (Set.image_congr fun q hq => ?_)
  obtain ⟨h0, hμ, hν, hμν⟩ := hq
  rw [gradU_congr S (hHH _ _ ⟨h0, hν⟩) (hHH _ _ ⟨hμ, hμν⟩)]

omit [NeZero N] in
theorem holderGradOn_congr {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} {U : Config N (SequenceAverages.N0 S)} {β : ℝ}
    {H H' : Form1 N (SequenceAverages.N0 S)} (hN : 2 * (S.L ^ j + 2) < SequenceAverages.N0 S)
    (hHH : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → H μ x = H' μ x) :
    holderGradOn S X j U β H = holderGradOn S X j U β H' := by
  have key : ∀ (i : Fin 4 × Fin 4) (x x' : Site (SequenceAverages.N0 S)),
      pairBox S (squareOffsets i.1 i.2) (squareOffsets_nonempty _ _) x x' ⊆ X → Blocks.d1 x x' ≤ S.L ^ j →
      Transports.gradU (aC S) U H i x = Transports.gradU (aC S) U H' i x ∧
        Transports.gradU (aC S) U H i x' = Transports.gradU (aC S) U H' i x' := by
    rintro ⟨μ, ν⟩ x x' hP hd
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := pair_bonds_of_box S hP (by omega)
    exact ⟨gradU_congr S (hHH _ _ a1) (hHH _ _ a2), gradU_congr S (hHH _ _ b1) (hHH _ _ b2)⟩
  have hset : holderTermsOn S.L j U β (Transports.gradU (aC S) U H)
      (fun q x x' => pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ X) =
      holderTermsOn S.L j U β (Transports.gradU (aC S) U H')
      (fun q x x' => pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ X) := by
    ext t
    constructor
    · rintro ⟨i, x, x', γ, hP, hne, hd, hγ, rfl⟩
      obtain ⟨e1, e2⟩ := key i x x' hP hd
      exact ⟨i, x, x', γ, hP, hne, hd, hγ, by rw [e1, e2]⟩
    · rintro ⟨i, x, x', γ, hP, hne, hd, hγ, rfl⟩
      obtain ⟨e1, e2⟩ := key i x x' hP hd
      exact ⟨i, x, x', γ, hP, hne, hd, hγ, by rw [e1, e2]⟩
  rw [holderGradOn, holderGradOn, holderNormOn, holderNormOn, hset]

/-- **`eq:direct-field` on `X` reads the field on the bonds of `X` only.** -/
theorem FieldBounds.congr {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} {U : Config N (SequenceAverages.N0 S)}
    {βd h : ℝ} {H H' : Form1 N (SequenceAverages.N0 S)} (hN : 2 * (S.L ^ j + 2) < SequenceAverages.N0 S)
    (hHH : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → H μ x = H' μ x) (hF : FieldBounds S X j U βd h H) :
    FieldBounds S X j U βd h H' :=
  { sup := (sup1On_congr hHH) ▸ hF.sup
    grad := (supGradOn_congr hHH) ▸ hF.grad
    holder := (holderGradOn_congr hN hHH) ▸ hF.holder }

end RetainedSmallField
end CoreLean
