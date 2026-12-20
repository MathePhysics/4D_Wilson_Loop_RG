import CoreLean.GridRestr

/-! # The products of three families with restrictions under grid maps

`FamTransport.prod3R`: the products `Y₀K₀K₁K₂Y₃` along the linked triples (`lem:walk-calculus`(ii) with `n = 3`, as in
`prod3_fam`), with restrictions `Y₀`, `Y₃` defined by the third index, correspond to the products along the corresponding
triples when the factors and the restrictions correspond. -/

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal

variable {N n : ℕ} {T T' : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {hM' : 12 ≤ T'.L ^ T'.mM}
  {hR' : 12 * T'.L ≤ T'.R} {X : Set (Site (SequenceAverages.N0 T))}
  {ΩD : Set (Tor (ellT T.L T.mT))} {ΩD' : Set (Tor (ellT T'.L T'.mT))} {RW : ℕ}
  {hD : GridDirichlet T hM hR ΩD} {hD' : GridDirichlet T' hM' hR' ΩD'}

/-- A linked triple from its components. -/
def mk3 {S₀ : SeqDom} {hM₀ : 12 ≤ S₀.L ^ S₀.mM} {hR₀ : 12 * S₀.L ≤ S₀.R} {Ω₀ : Set (Tor (ellT S₀.L S₀.mT))}
    {hD₀ : GridDirichlet S₀ hM₀ hR₀ Ω₀} {I0 I1 I2 : Type} {ω0 : I0 → RWalk hD₀ RW} {ω1 : I1 → RWalk hD₀ RW}
    {ω2 : I2 → RWalk hD₀ RW} (a0 : I0) (a1 : I1) (a2 : I2) (l01 : (ω0 a0).Linked (ω1 a1))
    (l12 : (ω1 a1).Linked (ω2 a2)) : Lk3 ω0 ω1 ω2 :=
  ⟨el3 a0 a1 a2, fun i k hik => by
    fin_cases i <;> fin_cases k <;> simp at hik
    · exact l01
    · exact l12⟩

lemma lk3_ext {S₀ : SeqDom} {hM₀ : 12 ≤ S₀.L ^ S₀.mM} {hR₀ : 12 * S₀.L ≤ S₀.R} {Ω₀ : Set (Tor (ellT S₀.L S₀.mT))}
    {hD₀ : GridDirichlet S₀ hM₀ hR₀ Ω₀} {I0 I1 I2 : Type} {ω0 : I0 → RWalk hD₀ RW} {ω1 : I1 → RWalk hD₀ RW}
    {ω2 : I2 → RWalk hD₀ RW} {j j' : Lk3 ω0 ω1 ω2} (h0 : j.1 0 = j'.1 0) (h1 : j.1 1 = j'.1 1)
    (h2 : j.1 2 = j'.1 2) : j = j' := by
  apply Subtype.ext
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

section Prod3

variable {τ : GridMap T T' n X} {hk : T'.k = T.k} {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] {Tt : E → E'} {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)}
  {supp : RWalk hD RW → Set (Site (SequenceAverages.N0 T))} {supp' : RWalk hD' RW → Set (Site (SequenceAverages.N0 T'))}

/-- **The products of three families with restrictions** (`lem:walk-calculus`(ii), `n = 3`, `prod3_fam`). -/
theorem FamTransport.prod3R {I0 I1 I2 I0' I1' I2' : Type}
    {ω0 : I0 → RWalk hD RW} {K0 : I0 → Quad T N → E →L[ℂ] E} {ω0' : I0' → RWalk hD' RW}
    {K0' : I0' → Quad T' N → E' →L[ℂ] E'} {ω1 : I1 → RWalk hD RW} {K1 : I1 → Quad T N → E →L[ℂ] E}
    {ω1' : I1' → RWalk hD' RW} {K1' : I1' → Quad T' N → E' →L[ℂ] E'} {ω2 : I2 → RWalk hD RW}
    {K2 : I2 → Quad T N → E →L[ℂ] E} {ω2' : I2' → RWalk hD' RW} {K2' : I2' → Quad T' N → E' →L[ℂ] E'}
    (h0 : FamTransport τ hk Tt Tt 𝔔 supp supp' ω0 K0 ω0' K0')
    (h1 : FamTransport τ hk Tt Tt 𝔔 supp supp' ω1 K1 ω1' K1')
    (h2 : FamTransport τ hk Tt Tt 𝔔 supp supp' ω2 K2 ω2' K2')
    (Y0 Y3 : I2 → E →L[ℂ] E) (Y0' Y3' : I2' → E' →L[ℂ] E')
    (hY : ∀ i i', supp (ω2 i) ⊆ X → WalkImage τ hk (ω2 i) (ω2' i') → ∀ g,
      Y0' i' (Tt g) = Tt (Y0 i g) ∧ Y3' i' (Tt g) = Tt (Y3 i g))
    (W : Lk3 ω0 ω1 ω2 → RWalk hD RW)
    (hW : ∀ j, (W j).cubes = (ω0 (j.1 0)).cubes ++ ((ω1 (j.1 1)).cubes ++ (ω2 (j.1 2)).cubes))
    (W' : Lk3 ω0' ω1' ω2' → RWalk hD' RW)
    (hW' : ∀ j, (W' j).cubes = (ω0' (j.1 0)).cubes ++ ((ω1' (j.1 1)).cubes ++ (ω2' (j.1 2)).cubes))
    (hsupp : ∀ j, supp (W j) = supp (ω0 (j.1 0)) ∪ (supp (ω1 (j.1 1)) ∪ supp (ω2 (j.1 2))))
    (hsupp' : ∀ j, supp' (W' j) = supp' (ω0' (j.1 0)) ∪ (supp' (ω1' (j.1 1)) ∪ supp' (ω2' (j.1 2))))
    (hX0 : ∀ ι, supp (ω0 ι) ⊆ X → (ω0 ι).X ⊆ X) (hX1 : ∀ ι, supp (ω1 ι) ⊆ X → (ω1 ι).X ⊆ X)
    (hX2 : ∀ ι, supp (ω2 ι) ⊆ X → (ω2 ι).X ⊆ X)
    (hl01 : ∀ a b a' b', supp (ω0 a) ⊆ X → supp (ω1 b) ⊆ X → supp' (ω0' a') ⊆ τ.map '' X →
      supp' (ω1' b') ⊆ τ.map '' X → WalkImage τ hk (ω0 a) (ω0' a') →
      WalkImage τ hk (ω1 b) (ω1' b') → ((ω0 a).Linked (ω1 b) ↔ (ω0' a').Linked (ω1' b')))
    (hl12 : ∀ a b a' b', supp (ω1 a) ⊆ X → supp (ω2 b) ⊆ X → supp' (ω1' a') ⊆ τ.map '' X →
      supp' (ω2' b') ⊆ τ.map '' X → WalkImage τ hk (ω1 a) (ω1' a') →
      WalkImage τ hk (ω2 b) (ω2' b') → ((ω1 a).Linked (ω2 b) ↔ (ω1' a').Linked (ω2' b'))) :
    FamTransport τ hk Tt Tt 𝔔 supp supp' W
      (fun j Φ => (Y0 (j.1 2)).comp ((K0 (j.1 0) Φ).comp ((K1 (j.1 1) Φ).comp ((K2 (j.1 2) Φ).comp (Y3 (j.1 2))))))
      W' (fun j Φ => (Y0' (j.1 2)).comp ((K0' (j.1 0) Φ).comp ((K1' (j.1 1) Φ).comp
        ((K2' (j.1 2) Φ).comp (Y3' (j.1 2)))))) := by
  obtain ⟨e0, he0⟩ := h0
  obtain ⟨e1, he1⟩ := h1
  obtain ⟨e2, he2⟩ := h2
  have himg0 : ∀ ι', WalkImage τ hk (ω0 (e0.symm ι').1) (ω0' ι'.1) := fun ι' => by
    have := (he0 (e0.symm ι')).1; rwa [e0.apply_symm_apply] at this
  have himg1 : ∀ ι', WalkImage τ hk (ω1 (e1.symm ι').1) (ω1' ι'.1) := fun ι' => by
    have := (he1 (e1.symm ι')).1; rwa [e1.apply_symm_apply] at this
  have himg2 : ∀ ι', WalkImage τ hk (ω2 (e2.symm ι').1) (ω2' ι'.1) := fun ι' => by
    have := (he2 (e2.symm ι')).1; rwa [e2.apply_symm_apply] at this
  -- the components of a triple in the region
  have hs : ∀ j : {j : Lk3 ω0 ω1 ω2 // supp (W j) ⊆ X},
      supp (ω0 (j.1.1 0)) ⊆ X ∧ supp (ω1 (j.1.1 1)) ⊆ X ∧ supp (ω2 (j.1.1 2)) ⊆ X := fun j => by
    have h := j.2
    rw [hsupp] at h
    exact ⟨fun x hx => h (Or.inl hx), fun x hx => h (Or.inr (Or.inl hx)), fun x hx => h (Or.inr (Or.inr hx))⟩
  have hs' : ∀ j : {j : Lk3 ω0' ω1' ω2' // supp' (W' j) ⊆ τ.map '' X},
      supp' (ω0' (j.1.1 0)) ⊆ τ.map '' X ∧ supp' (ω1' (j.1.1 1)) ⊆ τ.map '' X ∧
        supp' (ω2' (j.1.1 2)) ⊆ τ.map '' X := fun j => by
    have h := j.2
    rw [hsupp'] at h
    exact ⟨fun x hx => h (Or.inl hx), fun x hx => h (Or.inr (Or.inl hx)), fun x hx => h (Or.inr (Or.inr hx))⟩
  let fwd : {j : Lk3 ω0 ω1 ω2 // supp (W j) ⊆ X} → {j : Lk3 ω0' ω1' ω2' // supp' (W' j) ⊆ τ.map '' X} := fun j =>
    ⟨mk3 (e0 ⟨j.1.1 0, (hs j).1⟩).1 (e1 ⟨j.1.1 1, (hs j).2.1⟩).1 (e2 ⟨j.1.1 2, (hs j).2.2⟩).1
      ((hl01 _ _ _ _ (hs j).1 (hs j).2.1 (e0 _).2 (e1 _).2 (he0 _).1 (he1 _).1).1 (j.1.2 0 1 rfl))
      ((hl12 _ _ _ _ (hs j).2.1 (hs j).2.2 (e1 _).2 (e2 _).2 (he1 _).1 (he2 _).1).1 (j.1.2 1 2 rfl)),
      by
        rw [hsupp']
        exact Set.union_subset (e0 _).2 (Set.union_subset (e1 _).2 (e2 _).2)⟩
  let bwd : {j : Lk3 ω0' ω1' ω2' // supp' (W' j) ⊆ τ.map '' X} → {j : Lk3 ω0 ω1 ω2 // supp (W j) ⊆ X} := fun j =>
    ⟨mk3 (e0.symm ⟨j.1.1 0, (hs' j).1⟩).1 (e1.symm ⟨j.1.1 1, (hs' j).2.1⟩).1 (e2.symm ⟨j.1.1 2, (hs' j).2.2⟩).1
      ((hl01 _ _ _ _ (e0.symm _).2 (e1.symm _).2 (hs' j).1 (hs' j).2.1 (himg0 _) (himg1 _)).2 (j.1.2 0 1 rfl))
      ((hl12 _ _ _ _ (e1.symm _).2 (e2.symm _).2 (hs' j).2.1 (hs' j).2.2 (himg1 _) (himg2 _)).2 (j.1.2 1 2 rfl)),
      by
        rw [hsupp]
        exact Set.union_subset (e0.symm _).2 (Set.union_subset (e1.symm _).2 (e2.symm _).2)⟩
  have hfb : ∀ j, bwd (fwd j) = j := fun j => by
    apply Subtype.ext
    apply lk3_ext
    · show (e0.symm (e0 ⟨j.1.1 0, (hs j).1⟩)).1 = j.1.1 0
      rw [e0.symm_apply_apply]
    · show (e1.symm (e1 ⟨j.1.1 1, (hs j).2.1⟩)).1 = j.1.1 1
      rw [e1.symm_apply_apply]
    · show (e2.symm (e2 ⟨j.1.1 2, (hs j).2.2⟩)).1 = j.1.1 2
      rw [e2.symm_apply_apply]
  have hbf : ∀ j, fwd (bwd j) = j := fun j => by
    apply Subtype.ext
    apply lk3_ext
    · show (e0 (e0.symm ⟨j.1.1 0, (hs' j).1⟩)).1 = j.1.1 0
      rw [e0.apply_symm_apply]
    · show (e1 (e1.symm ⟨j.1.1 1, (hs' j).2.1⟩)).1 = j.1.1 1
      rw [e1.apply_symm_apply]
    · show (e2 (e2.symm ⟨j.1.1 2, (hs' j).2.2⟩)).1 = j.1.1 2
      rw [e2.apply_symm_apply]
  refine ⟨⟨fwd, bwd, hfb, hbf⟩, fun j => ⟨?_, fun Φ Φ' hΦ hE f => ?_⟩⟩
  · -- the concatenated walks are images
    show (W' (fwd j).1).cubes = _
    rw [hW', hW j.1, List.map_append, List.map_append]
    show (ω0' (e0 ⟨j.1.1 0, (hs j).1⟩).1).cubes ++ ((ω1' (e1 ⟨j.1.1 1, (hs j).2.1⟩).1).cubes ++
      (ω2' (e2 ⟨j.1.1 2, (hs j).2.2⟩).1).cubes) = _
    rw [(he0 ⟨j.1.1 0, (hs j).1⟩).1, (he1 ⟨j.1.1 1, (hs j).2.1⟩).1, (he2 ⟨j.1.1 2, (hs j).2.2⟩).1]
  · -- the operator identity, factor by factor
    have hXW : (W j.1).X = (ω0 (j.1.1 0)).X ∪ ((ω1 (j.1.1 1)).X ∪ (ω2 (j.1.1 2)).X) := by
      have e1' : (W j.1).cubes = (ω0 (j.1.1 0)).cubes ++ ((ω1 (j.1.1 1)).cubes ++ (ω2 (j.1.1 2)).cubes) := hW j.1
      unfold RWalk.X
      rw [e1']
      ext x
      simp only [List.mem_append, Set.mem_iUnion, Set.mem_union, exists_prop]
      constructor
      · rintro ⟨c, hc | hc | hc, hx⟩
        · exact Or.inl ⟨c, hc, hx⟩
        · exact Or.inr (Or.inl ⟨c, hc, hx⟩)
        · exact Or.inr (Or.inr ⟨c, hc, hx⟩)
      · rintro (⟨c, hc, hx⟩ | ⟨c, hc, hx⟩ | ⟨c, hc, hx⟩)
        · exact ⟨c, Or.inl hc, hx⟩
        · exact ⟨c, Or.inr (Or.inl hc), hx⟩
        · exact ⟨c, Or.inr (Or.inr hc), hx⟩
    have hsub0 : (ω0 (j.1.1 0)).X ⊆ (W j.1).X := hXW ▸ Set.subset_union_left
    have hsub1 : (ω1 (j.1.1 1)).X ⊆ (W j.1).X := hXW ▸ fun x hx => Or.inr (Or.inl hx)
    have hsub2 : (ω2 (j.1.1 2)).X ⊆ (W j.1).X := hXW ▸ fun x hx => Or.inr (Or.inr hx)
    have hX0' := hX0 _ (hs j).1
    have hX1' := hX1 _ (hs j).2.1
    have hX2' := hX2 _ (hs j).2.2
    have hE0 : Φ'.EqOn (τ.transportQuad (ω0 (j.1.1 0)).X Φ) (τ.map '' (ω0 (j.1.1 0)).X) :=
      Quad.EqOn.trans' (hE.mono (Set.image_mono hsub0)) (τ.transportQuad_eqOn hsub0 hX0' Φ)
    have hE1 : Φ'.EqOn (τ.transportQuad (ω1 (j.1.1 1)).X Φ) (τ.map '' (ω1 (j.1.1 1)).X) :=
      Quad.EqOn.trans' (hE.mono (Set.image_mono hsub1)) (τ.transportQuad_eqOn hsub1 hX1' Φ)
    have hE2 : Φ'.EqOn (τ.transportQuad (ω2 (j.1.1 2)).X Φ) (τ.map '' (ω2 (j.1.1 2)).X) :=
      Quad.EqOn.trans' (hE.mono (Set.image_mono hsub2)) (τ.transportQuad_eqOn hsub2 hX2' Φ)
    obtain ⟨hY0, hY3⟩ := hY _ _ (hs j).2.2 (he2 ⟨j.1.1 2, (hs j).2.2⟩).1 f
    show (Y0' (e2 ⟨j.1.1 2, (hs j).2.2⟩).1) ((K0' (e0 ⟨j.1.1 0, (hs j).1⟩).1 Φ')
        ((K1' (e1 ⟨j.1.1 1, (hs j).2.1⟩).1 Φ') ((K2' (e2 ⟨j.1.1 2, (hs j).2.2⟩).1 Φ')
          ((Y3' (e2 ⟨j.1.1 2, (hs j).2.2⟩).1) (Tt f))))) =
      Tt ((Y0 (j.1.1 2)) ((K0 (j.1.1 0) Φ) ((K1 (j.1.1 1) Φ) ((K2 (j.1.1 2) Φ) ((Y3 (j.1.1 2)) f)))))
    rw [hY3, (he2 ⟨j.1.1 2, (hs j).2.2⟩).2 Φ Φ' (hΦ.mono hsub2) hE2, (he1 ⟨j.1.1 1, (hs j).2.1⟩).2 Φ Φ'
      (hΦ.mono hsub1) hE1, (he0 ⟨j.1.1 0, (hs j).1⟩).2 Φ Φ' (hΦ.mono hsub0) hE0,
      (hY _ _ (hs j).2.2 (he2 ⟨j.1.1 2, (hs j).2.2⟩).1 _).1]

end Prod3

/-- A linked pair from its components. -/
def mk2 {S₀ : SeqDom} {hM₀ : 12 ≤ S₀.L ^ S₀.mM} {hR₀ : 12 * S₀.L ≤ S₀.R} {Ω₀ : Set (Tor (ellT S₀.L S₀.mT))}
    {hD₀ : GridDirichlet S₀ hM₀ hR₀ Ω₀} {I0 I1 : Type} {ω0 : I0 → RWalk hD₀ RW} {ω1 : I1 → RWalk hD₀ RW}
    (a0 : I0) (a1 : I1) (l01 : (ω0 a0).Linked (ω1 a1)) : Lk2 ω0 ω1 :=
  ⟨el2 a0 a1, fun i k hik => by
    fin_cases i <;> fin_cases k <;> simp at hik
    exact l01⟩

lemma lk2_ext {S₀ : SeqDom} {hM₀ : 12 ≤ S₀.L ^ S₀.mM} {hR₀ : 12 * S₀.L ≤ S₀.R} {Ω₀ : Set (Tor (ellT S₀.L S₀.mT))}
    {hD₀ : GridDirichlet S₀ hM₀ hR₀ Ω₀} {I0 I1 : Type} {ω0 : I0 → RWalk hD₀ RW} {ω1 : I1 → RWalk hD₀ RW}
    {j j' : Lk2 ω0 ω1} (h0 : j.1 0 = j'.1 0) (h1 : j.1 1 = j'.1 1) : j = j' := by
  apply Subtype.ext
  funext i
  fin_cases i
  · exact h0
  · exact h1

section Prod2

variable {τ : GridMap T T' n X} {hk : T'.k = T.k} {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] {Tt : E → E'} {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)}
  {supp : RWalk hD RW → Set (Site (SequenceAverages.N0 T))} {supp' : RWalk hD' RW → Set (Site (SequenceAverages.N0 T'))}

/-- **The products of two families with restrictions** (`lem:walk-calculus`(ii), `n = 2`, `prod2_fam`). -/
theorem FamTransport.prod2R {I0 I1 I0' I1' : Type}
    {ω0 : I0 → RWalk hD RW} {K0 : I0 → Quad T N → E →L[ℂ] E} {ω0' : I0' → RWalk hD' RW}
    {K0' : I0' → Quad T' N → E' →L[ℂ] E'} {ω1 : I1 → RWalk hD RW} {K1 : I1 → Quad T N → E →L[ℂ] E}
    {ω1' : I1' → RWalk hD' RW} {K1' : I1' → Quad T' N → E' →L[ℂ] E'}
    (h0 : FamTransport τ hk Tt Tt 𝔔 supp supp' ω0 K0 ω0' K0')
    (h1 : FamTransport τ hk Tt Tt 𝔔 supp supp' ω1 K1 ω1' K1')
    (Y0 Y2 : I1 → E →L[ℂ] E) (Y0' Y2' : I1' → E' →L[ℂ] E')
    (hY : ∀ i i', supp (ω1 i) ⊆ X → WalkImage τ hk (ω1 i) (ω1' i') → ∀ g,
      Y0' i' (Tt g) = Tt (Y0 i g) ∧ Y2' i' (Tt g) = Tt (Y2 i g))
    (W : Lk2 ω0 ω1 → RWalk hD RW) (hW : ∀ j, (W j).cubes = (ω0 (j.1 0)).cubes ++ (ω1 (j.1 1)).cubes)
    (W' : Lk2 ω0' ω1' → RWalk hD' RW) (hW' : ∀ j, (W' j).cubes = (ω0' (j.1 0)).cubes ++ (ω1' (j.1 1)).cubes)
    (hsupp : ∀ j, supp (W j) = supp (ω0 (j.1 0)) ∪ supp (ω1 (j.1 1)))
    (hsupp' : ∀ j, supp' (W' j) = supp' (ω0' (j.1 0)) ∪ supp' (ω1' (j.1 1)))
    (hX0 : ∀ ι, supp (ω0 ι) ⊆ X → (ω0 ι).X ⊆ X) (hX1 : ∀ ι, supp (ω1 ι) ⊆ X → (ω1 ι).X ⊆ X)
    (hl01 : ∀ a b a' b', supp (ω0 a) ⊆ X → supp (ω1 b) ⊆ X → supp' (ω0' a') ⊆ τ.map '' X →
      supp' (ω1' b') ⊆ τ.map '' X → WalkImage τ hk (ω0 a) (ω0' a') →
      WalkImage τ hk (ω1 b) (ω1' b') → ((ω0 a).Linked (ω1 b) ↔ (ω0' a').Linked (ω1' b'))) :
    FamTransport τ hk Tt Tt 𝔔 supp supp' W
      (fun j Φ => (Y0 (j.1 1)).comp ((K0 (j.1 0) Φ).comp ((K1 (j.1 1) Φ).comp (Y2 (j.1 1)))))
      W' (fun j Φ => (Y0' (j.1 1)).comp ((K0' (j.1 0) Φ).comp ((K1' (j.1 1) Φ).comp (Y2' (j.1 1))))) := by
  obtain ⟨e0, he0⟩ := h0
  obtain ⟨e1, he1⟩ := h1
  have himg0 : ∀ ι', WalkImage τ hk (ω0 (e0.symm ι').1) (ω0' ι'.1) := fun ι' => by
    have := (he0 (e0.symm ι')).1; rwa [e0.apply_symm_apply] at this
  have himg1 : ∀ ι', WalkImage τ hk (ω1 (e1.symm ι').1) (ω1' ι'.1) := fun ι' => by
    have := (he1 (e1.symm ι')).1; rwa [e1.apply_symm_apply] at this
  have hs : ∀ j : {j : Lk2 ω0 ω1 // supp (W j) ⊆ X}, supp (ω0 (j.1.1 0)) ⊆ X ∧ supp (ω1 (j.1.1 1)) ⊆ X :=
    fun j => by
      have h := j.2
      rw [hsupp] at h
      exact ⟨fun x hx => h (Or.inl hx), fun x hx => h (Or.inr hx)⟩
  have hs' : ∀ j : {j : Lk2 ω0' ω1' // supp' (W' j) ⊆ τ.map '' X},
      supp' (ω0' (j.1.1 0)) ⊆ τ.map '' X ∧ supp' (ω1' (j.1.1 1)) ⊆ τ.map '' X := fun j => by
    have h := j.2
    rw [hsupp'] at h
    exact ⟨fun x hx => h (Or.inl hx), fun x hx => h (Or.inr hx)⟩
  let fwd : {j : Lk2 ω0 ω1 // supp (W j) ⊆ X} → {j : Lk2 ω0' ω1' // supp' (W' j) ⊆ τ.map '' X} := fun j =>
    ⟨mk2 (e0 ⟨j.1.1 0, (hs j).1⟩).1 (e1 ⟨j.1.1 1, (hs j).2⟩).1
      ((hl01 _ _ _ _ (hs j).1 (hs j).2 (e0 _).2 (e1 _).2 (he0 _).1 (he1 _).1).1 (j.1.2 0 1 rfl)),
      by rw [hsupp']; exact Set.union_subset (e0 _).2 (e1 _).2⟩
  let bwd : {j : Lk2 ω0' ω1' // supp' (W' j) ⊆ τ.map '' X} → {j : Lk2 ω0 ω1 // supp (W j) ⊆ X} := fun j =>
    ⟨mk2 (e0.symm ⟨j.1.1 0, (hs' j).1⟩).1 (e1.symm ⟨j.1.1 1, (hs' j).2⟩).1
      ((hl01 _ _ _ _ (e0.symm _).2 (e1.symm _).2 (hs' j).1 (hs' j).2 (himg0 _) (himg1 _)).2 (j.1.2 0 1 rfl)),
      by rw [hsupp]; exact Set.union_subset (e0.symm _).2 (e1.symm _).2⟩
  have hfb : ∀ j, bwd (fwd j) = j := fun j => by
    apply Subtype.ext
    apply lk2_ext
    · show (e0.symm (e0 ⟨j.1.1 0, (hs j).1⟩)).1 = j.1.1 0
      rw [e0.symm_apply_apply]
    · show (e1.symm (e1 ⟨j.1.1 1, (hs j).2⟩)).1 = j.1.1 1
      rw [e1.symm_apply_apply]
  have hbf : ∀ j, fwd (bwd j) = j := fun j => by
    apply Subtype.ext
    apply lk2_ext
    · show (e0 (e0.symm ⟨j.1.1 0, (hs' j).1⟩)).1 = j.1.1 0
      rw [e0.apply_symm_apply]
    · show (e1 (e1.symm ⟨j.1.1 1, (hs' j).2⟩)).1 = j.1.1 1
      rw [e1.apply_symm_apply]
  refine ⟨⟨fwd, bwd, hfb, hbf⟩, fun j => ⟨?_, fun Φ Φ' hΦ hE f => ?_⟩⟩
  · show (W' (fwd j).1).cubes = _
    rw [hW', hW j.1, List.map_append]
    show (ω0' (e0 ⟨j.1.1 0, (hs j).1⟩).1).cubes ++ (ω1' (e1 ⟨j.1.1 1, (hs j).2⟩).1).cubes = _
    rw [(he0 ⟨j.1.1 0, (hs j).1⟩).1, (he1 ⟨j.1.1 1, (hs j).2⟩).1]
  · have hXW := RWalk.X_of_append (hW j.1)
    have hsub0 : (ω0 (j.1.1 0)).X ⊆ (W j.1).X := hXW ▸ Set.subset_union_left
    have hsub1 : (ω1 (j.1.1 1)).X ⊆ (W j.1).X := hXW ▸ Set.subset_union_right
    have hE0 : Φ'.EqOn (τ.transportQuad (ω0 (j.1.1 0)).X Φ) (τ.map '' (ω0 (j.1.1 0)).X) :=
      Quad.EqOn.trans' (hE.mono (Set.image_mono hsub0)) (τ.transportQuad_eqOn hsub0 (hX0 _ (hs j).1) Φ)
    have hE1 : Φ'.EqOn (τ.transportQuad (ω1 (j.1.1 1)).X Φ) (τ.map '' (ω1 (j.1.1 1)).X) :=
      Quad.EqOn.trans' (hE.mono (Set.image_mono hsub1)) (τ.transportQuad_eqOn hsub1 (hX1 _ (hs j).2) Φ)
    obtain ⟨hY0, hY2⟩ := hY _ _ (hs j).2 (he1 ⟨j.1.1 1, (hs j).2⟩).1 f
    show (Y0' (e1 ⟨j.1.1 1, (hs j).2⟩).1) ((K0' (e0 ⟨j.1.1 0, (hs j).1⟩).1 Φ')
        ((K1' (e1 ⟨j.1.1 1, (hs j).2⟩).1 Φ') ((Y2' (e1 ⟨j.1.1 1, (hs j).2⟩).1) (Tt f)))) =
      Tt ((Y0 (j.1.1 1)) ((K0 (j.1.1 0) Φ) ((K1 (j.1.1 1) Φ) ((Y2 (j.1.1 1)) f))))
    rw [hY2, (he1 ⟨j.1.1 1, (hs j).2⟩).2 Φ Φ' (hΦ.mono hsub1) hE1, (he0 ⟨j.1.1 0, (hs j).1⟩).2 Φ Φ'
      (hΦ.mono hsub0) hE0, (hY _ _ (hs j).2 (he1 ⟨j.1.1 1, (hs j).2⟩).1 _).1]

end Prod2

end GridMaps
end CoreLean
