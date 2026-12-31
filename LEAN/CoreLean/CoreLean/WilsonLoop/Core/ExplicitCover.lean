module

public import CoreLean.WilsonLoop.Core.BaseFormBounds
public import CoreLean.WilsonLoop.Core.CurrentLocality
public import CoreLean.WilsonLoop.Core.ExplicitLocal
public import CoreLean.WilsonLoop.Core.GluedFamilyTwist
public import CoreLean.WilsonLoop.Core.JoinedPairs

/-!
# The explicit conditions and the Hölder bound on a set covered by two others

Core, `prop:membership-operation`, `prop:third-pair`: outside the old region the room for the change of the centre is `2^{-(n-i)}` times a constant where the old layer `i` is the one of the argument, and
it is a constant in the shells around the old region, where the layer of the argument is `n > i`. The conditions at a site read its ball of the radius `a_i + 2a_0` only, so the two cases are treated apart.

* `FormsAnalyticAt.mono_set`, `FormsReal.mono_set`, `HasHolderBound.mono_set`: a smaller set.
* `ExplicitConditions.of_cover`, `HasHolderBound.of_cover`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages Transports LatticePaths Blocks PairConcrete RetainedSmallField RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {he₀ : C.eM ≤ C.mT} {R₀ : ℕ} [NeZero R₀]

section Mono

variable {S : SeqDom} {X X' : Set (Tor (ellT S.L S.mT))}

omit [NeZero N] in
/-- Forms which are holomorphic where the conditions on `X'` read them are so for a smaller set. -/
theorem FormsAnalyticAt.mono_set {F : ℂ → BaseForms N S} {z : ℂ} (h : FormsAnalyticAt (S := S) X' F z) (hX : X ⊆ X') : FormsAnalyticAt (S := S) X F z := by
  have hf : fineSet S X ⊆ fineSet S X' := Set.preimage_mono hX
  have hb (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : x ∈ SequenceOperators.bondsOf (fineSet S X) μ) : x ∈ SequenceOperators.bondsOf (fineSet S X') μ := ⟨hf hx.1, hf hx.2⟩
  exact ⟨fun μ x hx ↦ h.A μ x (hb μ x hx), fun μ ν x hne hx ↦ h.K μ ν x hne (hx.mono hf), fun x hx ↦ h.ψ x (hf hx),
    fun μ x hx ↦ h.p μ x ⟨hb μ x hx.1, fun ν hν ↦ ⟨(hx.2 ν hν).1.mono hf, (hx.2 ν hν).2.mono hf⟩⟩, fun μ x hx ↦ h.base μ x (hb μ x hx)⟩

omit [NeZero N] in
/-- Forms which are real where the conditions on `X'` read them are so for a smaller set. -/
theorem FormsReal.mono_set {F : BaseForms N S} (h : FormsReal (S := S) G X' F) (hX : X ⊆ X') : FormsReal (S := S) G X F := by
  have hf : fineSet S X ⊆ fineSet S X' := Set.preimage_mono hX
  have hb (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : x ∈ SequenceOperators.bondsOf (fineSet S X) μ) : x ∈ SequenceOperators.bondsOf (fineSet S X') μ := ⟨hf hx.1, hf hx.2⟩
  exact ⟨fun μ x hx ↦ h.A μ x (hb μ x hx), fun μ ν x hne hx ↦ h.K μ ν x hne (hx.mono hf), fun x hx ↦ h.ψ x (hf hx),
    fun μ x hx ↦ h.p μ x ⟨hb μ x hx.1, fun ν hν ↦ ⟨(hx.2 ν hν).1.mono hf, (hx.2 ν hν).2.mono hf⟩⟩, fun μ x hx ↦ h.base μ x (hb μ x hx)⟩

omit [NeZero N] in
/-- The Hölder bound on a smaller set. -/
theorem HasHolderBound.mono_set {β : ℝ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {j : ℕ} {t : ℕ → ℝ} {U : Config N (SequenceAverages.N0 S)} {A : Form1 N (SequenceAverages.N0 S)}
    (h : HasHolderBound S β Ω j X' t U A) (hX : X ⊆ X') : HasHolderBound S β Ω j X t U A :=
  fun i x hi μ ν x' γ hp ↦ h i x hi μ ν x' γ fun y hy κ l ↦ (hp y hy κ l).mono (Set.preimage_mono hX)

end Mono

/-- Near every site of `X`, within the distance `a_i + 2a_0` of a site of the layer `i`, the set `X` lies in `X₁` or in `X₂`. -/
def IsNearCover (C : CubeSystem) (Λ : ℕ → Finset (Site C.size)) (j : ℕ) (X X₁ X₂ : Finset (Site C.size)) : Prop :=
  ∀ x ∈ X, ∀ i ≤ j, x ∈ layerOf Λ j X i → (∀ y ∈ X, dinf x y ≤ C.L ^ i + 2 → y ∈ X₁) ∨ ∀ y ∈ X, dinf x y ≤ C.L ^ i + 2 → y ∈ X₂

/-- **The explicit conditions on a covered set**: with the factors `d₁` on `X₁` and `d₂` on `X₂` they hold with factors `d ≥ d₁, d₂` on `X`. -/
theorem ExplicitConditions.of_cover (D₀ : DomainSeq C.toScales C.eM he₀ R₀) {β CJ : ℝ} {d d₁ d₂ ρ₀ ρ₁ : ℕ → ℝ} {j : ℕ} {Λ : ℕ → Finset (Site C.size)} {X X₁ X₂ : Finset (Site C.size)}
    {Ω : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))} {Y Y₁ Y₂ : Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))} (hΩ : ∀ i, Ω i = C.toTorus (Λ i)) (hY : Y = C.toTorus X) (hY₁ : Y₁ = C.toTorus X₁)
    (hY₂ : Y₂ = C.toTorus X₂) (hΛ : Λ 0 = Finset.univ) (hρ₀ : ∀ i, 0 ≤ ρ₀ i) (hρ₁ : ∀ i, 0 ≤ ρ₁ i) (hCJ : 0 < CJ) (hcov : IsNearCover C Λ j X X₁ X₂)
    (hd₁ : ∀ i ≤ j, 0 ≤ d₁ i ∧ d₁ i ≤ d i) (hd₂ : ∀ i ≤ j, 0 ≤ d₂ i ∧ d₂ i ≤ d i)
    {W U : Config N (SequenceAverages.N0 D₀.toSeqDom)} {J A : Form1 N (SequenceAverages.N0 D₀.toSeqDom)} {F : SecondEntryForms N (SequenceAverages.N0 D₀.toSeqDom)}
    (h₁ : ExplicitConditions D₀.toSeqDom G β Ω j Y₁ d₁ ρ₀ ρ₁ CJ W J U A F.K F.ψ F.p) (h₂ : ExplicitConditions D₀.toSeqDom G β Ω j Y₂ d₂ ρ₀ ρ₁ CJ W J U A F.K F.ψ F.p) :
    ExplicitConditions D₀.toSeqDom G β Ω j Y d ρ₀ ρ₁ CJ W J U A F.K F.ψ F.p := by
  obtain rfl : Ω = fun i ↦ C.toTorus (Λ i) := funext hΩ
  subst hY hY₁ hY₂
  have e := D₀.size_eq_N0
  have eW : (W.cast e.symm).cast e = W := by rw [Config.cast_cast, Config.cast_rfl]
  have eU : (U.cast e.symm).cast e = U := by rw [Config.cast_cast, Config.cast_rfl]
  have eJ : Form1.cast e (Form1.cast e.symm J) = J := by rw [Form1.cast_cast, Form1.cast_rfl]
  have eA : Form1.cast e (Form1.cast e.symm A) = A := by rw [Form1.cast_cast, Form1.cast_rfl]
  have eF : (F.cast e.symm).cast e = F := SecondEntryForms.cast_cast_symm _ _
  have key := ExplicitConditions.of_near (X := X) (Ω := Λ) (d := d) (ρ₀ := ρ₀) (ρ₁ := ρ₁) (CJ := CJ) (β := β) (j := j) (W := W.cast e.symm) (U := U.cast e.symm) (J := Form1.cast e.symm J) (A := Form1.cast e.symm A)
    (F := F.cast e.symm) (G := G) D₀ hΛ hρ₀ hρ₁ hCJ
    (fun μ x ↦ by have t := h₁.real_mem μ (x.cast e); rwa [← eU, Config.cast_apply_cast] at t)
    (fun μ x ↦ by have t := h₁.pair_mem μ (x.cast e); rwa [← eW, Config.cast_apply_cast] at t)
    (fun x hx i hi hl ↦ by
      have hball (y : Site C.size) (hy : y ∈ siteNbhd {x} (C.L ^ i + 2)) : dinf x y ≤ C.L ^ i + 2 := by
        obtain ⟨w, hw, hw'⟩ := mem_siteNbhd.1 hy
        obtain rfl := Finset.mem_singleton.1 hw
        rwa [dinf_comm]
      rcases hcov x hx i hi hl with h | h
      · exact ⟨X₁, d₁, fun y hy hy' ↦ h y hy (hball y hy'), fun l hl' ↦ (hd₁ l hl').1, (hd₁ i hi).2, by rw [eW, eJ, eU, eA, eF]; exact h₁⟩
      · exact ⟨X₂, d₂, fun y hy hy' ↦ h y hy (hball y hy'), fun l hl' ↦ (hd₂ l hl').1, (hd₂ i hi).2, by rw [eW, eJ, eU, eA, eF]; exact h₂⟩)
  rwa [eW, eJ, eU, eA, eF] at key

omit [NeZero N] in
/-- **The Hölder bound on a covered set.** -/
theorem HasHolderBound.of_cover (D₀ : DomainSeq C.toScales C.eM he₀ R₀) {β : ℝ} {t t₁ t₂ : ℕ → ℝ} {j : ℕ} {Λ : ℕ → Finset (Site C.size)} {X X₁ X₂ : Finset (Site C.size)}
    {Ω : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))} {Y Y₁ Y₂ : Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))} (hΩ : ∀ i, Ω i = C.toTorus (Λ i)) (hY : Y = C.toTorus X) (hY₁ : Y₁ = C.toTorus X₁)
    (hY₂ : Y₂ = C.toTorus X₂) (hcov : IsNearCover C Λ j X X₁ X₂) (ht₁ : ∀ i ≤ j, t₁ i ≤ t i) (ht₂ : ∀ i ≤ j, t₂ i ≤ t i)
    {U : Config N (SequenceAverages.N0 D₀.toSeqDom)} {A : Form1 N (SequenceAverages.N0 D₀.toSeqDom)}
    (h₁ : HasHolderBound D₀.toSeqDom β Ω j Y₁ t₁ U A) (h₂ : HasHolderBound D₀.toSeqDom β Ω j Y₂ t₂ U A) : HasHolderBound D₀.toSeqDom β Ω j Y t U A := by
  obtain rfl : Ω = fun i ↦ C.toTorus (Λ i) := funext hΩ
  subst hY hY₁ hY₂
  intro i x hi μ ν x' γ hp hne hd hγ
  obtain ⟨x, rfl⟩ := Site.cast_surjective D₀.size_eq_N0 x
  have hp' (y : Site C.size) (hy : d1 (x.cast D₀.size_eq_N0) (y.cast D₀.size_eq_N0) ≤ d1 (x.cast D₀.size_eq_N0) x') (κ l : Fin 4) : plaqCorners y κ l ⊆ X :=
    (plaqIn_fineSet_cast_iff (D₀.ef_preimage_toTorus X)).1 (hp (y.cast D₀.size_eq_N0) hy κ l)
  have hxX : x ∈ X := hp' x (by simp [d1_self]) μ ν (mem_plaqCorners_self x μ ν)
  obtain ⟨hij, hl⟩ := (D₀.inLayer_toTorus_iff hxX).1 hi
  have near (y : Site C.size) (hy : d1 (x.cast D₀.size_eq_N0) (y.cast D₀.size_eq_N0) ≤ d1 (x.cast D₀.size_eq_N0) x') (κ l : Fin 4) (v : Site C.size) (hv : v ∈ plaqCorners y κ l) : dinf x v ≤ C.L ^ i + 2 := by
    have hxy : d1 x y ≤ C.L ^ i := by
      have h := hy.trans hd
      rwa [d1_cast] at h
    exact (dinf_triangle x y v).trans (Nat.add_le_add ((dinf_le_d1 x y).trans hxy) ((dinf_comm y v).trans_le (dinf_le_two_of_mem_plaqCorners hv)))
  have sub {Z : Finset (Site C.size)} (h : ∀ y ∈ X, dinf x y ≤ C.L ^ i + 2 → y ∈ Z) (y : Site (SequenceAverages.N0 D₀.toSeqDom)) (hy : d1 (x.cast D₀.size_eq_N0) y ≤ d1 (x.cast D₀.size_eq_N0) x') (κ l : Fin 4) :
      PlaqIn (fineSet D₀.toSeqDom (C.toTorus Z)) κ l y := by
    obtain ⟨y, rfl⟩ := Site.cast_surjective D₀.size_eq_N0 y
    exact (plaqIn_fineSet_cast_iff (D₀.ef_preimage_toTorus Z)).2 fun v hv ↦ h v (hp' y hy κ l hv) (near y hy κ l v hv)
  rcases hcov x hxX i hij hl with h | h
  · exact (h₁ i _ hi μ ν x' γ (sub h) hne hd hγ).trans (ht₁ i hij)
  · exact (h₂ i _ hi μ ν x' γ (sub h) hne hd hγ).trans (ht₂ i hij)

end CoreLean.WilsonLoop

end
