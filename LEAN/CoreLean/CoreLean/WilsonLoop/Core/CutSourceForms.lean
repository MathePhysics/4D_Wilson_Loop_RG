module

public import CoreLean.WilsonLoop.Core.CutSourceLiftPart
public import CoreLean.WilsonLoop.Core.CutSourceRegion

/-!
# The forms of the source of the third field, and their size

Core `lem:cut-source-size`: in the frame of the pair of the second configuration the source of the
third field is `𝔧' = θ²J' + θ(1 - θ)𝕁'₂ + (1 - θ)Q^Tθ₁μ`.  Under the suppositions (a), (b), (c) of
the lemma it is `D^*K + Dψ + p` over the configuration `𝖢'₂ = e^{ia₀𝔞}V` of the pair, with forms
which vanish beyond the distance `11M_ca_h` from `𝒲₂`, and with five numbers of at most
`C(α₀ + r + γ_c)` in the units of the old sequence.

## Main definitions

* `Label.AreSmallOld.IsCutSourceData`: the suppositions (a), (b), (c) and those on `θ` and `θ₁`.
* `Label.AreSmallOld.cutSourceForms`: the forms of `𝔧'`.
* `Label.cutSourceFormsConst`: the constant `C`.

## Main statements

* `Label.AreSmallOld.secondEntry_cutSourceForms`: the second entry of the forms is `𝔧'`.
* `Label.exists_isOfUnitSizeOn_cutSourceForms`: the size of the forms.
* `Label.AreSmallOld.cutSourceForms_eq_zero`: they vanish beyond `11M_ca_h` from `𝒲₂`.

## Implementation notes

* **The background.**  The Core writes the forms over the gauge field `U'`.  The operator `G̃` of
  `prop:parameter-field` at the pair has the differences of the configuration of the pair, which is
  complex.  So the forms are taken over that configuration, with the remainder of
  `SecondEntryForms.withConfig`.
* **The values.**  They are not shown to lie in `𝔤ᶜ`, since the transposes of the averages are taken
  with all matrices as values.  `DomainSeq.decaysFrom_cubeForce` does not need it.

## References

* Core `lem:cut-source-size`, `def:chain-fields`, `eq:local-divergence-size`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticeKappa

variable {N : ℕ} {G : GaugeGroup N}

/-! ### Forms which vanish near a site -/

section Zero

variable {S : Scales} {F : SecondEntryForms N S.size} {a : ℂ} {U : Config N S.size}
  {X : Finset (Site S.size)}

/-- The forms with respect to another configuration vanish at a bond at which the second entry and
the forms near the bond vanish. -/
theorem SecondEntryForms.withConfig_p_eq_zero {J : bondsIn X → Matrix (Fin N) (Fin N) ℂ}
    {μ : Fin 4} {x : Site S.size} (hJ : ∀ h, J ⟨(μ, x), h⟩ = 0)
    (hK : ∀ z, d1 x z ≤ 1 → (∀ μ ν, F.K μ ν z = 0) ∧ F.ψ z = 0) :
    (F.withConfig a U X J).p μ x = 0 := by
  have h₀ := hK x (by simp [Transports.d1_self])
  by_cases hb : (μ, x) ∈ innerBondsIn X
  · have h₁ : Ds2 a U F.K μ x = 0 := sum_eq_zero fun ν _ ↦ by
      split_ifs
      · simp [Dbw, h₀.1, (hK (x - unit _ ν) (WalkLocal.d1_sub_unit_le x ν)).1, Ad]
      · rfl
    have h₂ : D0 a U F.ψ μ x = 0 := by
      simp [D0, Dfw, h₀.2, (hK (x + unit _ μ) (WalkLocal.d1_add_unit_le x μ)).2, Ad]
    rw [SecondEntryForms.withConfig_p_of_mem hb, hJ, h₁, h₂, sub_zero, sub_zero]
  · exact SecondEntryForms.withConfig_p_of_notMem hb

/-- Forms which vanish within the unit of a site have the size `0` there. -/
theorem SecondEntryForms.isOfSizeOn_singleton_of_eq_zero {x : Site S.size} {j : ℕ} {β γ : ℝ}
    (hγ : 0 ≤ γ) (hK : ∀ z, d1 x z ≤ S.L ^ j → (∀ μ ν, F.K μ ν z = 0) ∧ F.ψ z = 0)
    (hp : ∀ μ, F.p μ x = 0) : F.IsOfSizeOn U X {x} j β γ := by
  have h₀ := hK x (by simp [Transports.d1_self])
  have hc : 0 ≤ γ / S.spacing j ^ 2 := by positivity
  refine ⟨fun y hy μ ν _ ↦ ?_, fun i y z γ' hy _ _ _ hd _ ↦ ?_, fun y hy _ ↦ ?_,
    fun i y z γ' hy _ _ _ hd _ ↦ ?_, fun b _ hb ↦ ?_⟩
  · simpa [mem_singleton.1 hy, h₀.1] using hγ
  · obtain rfl := mem_singleton.1 hy
    simp only [(hK z hd).1, h₀.1, Ad, mul_zero, zero_mul, sub_zero, norm_zero]
    positivity
  · simpa [mem_singleton.1 hy, h₀.2] using hγ
  · obtain rfl := mem_singleton.1 hy
    simp only [(hK z hd).2, h₀.2, Ad, mul_zero, zero_mul, sub_zero, norm_zero]
    positivity
  · simpa [mem_singleton.1 hb, hp] using hγ

end Zero

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The constant of the size of the source** (Core `lem:cut-source-size`), which depends on `L`,
on `N`, and on the constant `C_μ` of the estimate of the lifts only. -/
def cutSourceFormsConst (N L : ℕ) (Cμ : ℝ) : ℝ :=
  7 * (17 * (1029 * N + (L : ℝ) ^ 3) + 9) + 32 * N * Cμ

namespace AreSmallOld

variable [NeZero N]

/-- **The suppositions (a), (b), (c) of `lem:cut-source-size`** (Core), and those on the functions
`θ` and `θ₁` of `def:chain-fields`, on the cubes of the domain `Y`: the configuration of the pair in
the frame is `𝖢'₂ = e^{ia₀𝔞}V`, and its second entry next to `𝒲₂` and outside of it, where alone the cut-off reads it, is `𝕁'₂`, with forms `F`. -/
structure IsCutSourceData (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)
    (Y : Finset (C.pi n ℓ.ord_le).Idx) (θ θ₁ : Site C.size → ℝ) (V : Config N C.size)
    (A J₂ : Form1 N C.size) (F : SecondEntryForms N C.size) (β α r γ : ℝ) : Prop where
  isChainCut : ℓ.IsChainCut P 𝒳 𝔟.eMc θ θ₁
  mem_Icc : ∀ x, θ x ∈ Set.Icc 0 1
  mem_Icc' : ∀ x, θ₁ x ∈ Set.Icc 0 1
  /-- `a_h‖∂θ‖_∞ ≤ 1`, along paths. -/
  abs_sub_le : ∀ x z, |θ x - θ z| ≤ (d1 x z : ℝ) / (C.L : ℝ) ^ P.oldOrder n
  /-- (a): the current of the configuration which equals `V` on the bonds of `𝒲₂` and `1` on the
  other bonds is at most `αa_j⁻³` at the bonds of the domain `Ω_j` of the old sequence which start in `W'`, whose plaquettes lie in `W⁺`. -/
  current_le : ∀ j, ∀ b ∈ bondsIn (ℓ.chainOldΩ P 𝒳 j), b.2 ∈ ℓ.linkSupport → C.spacing j ^ 3 *
    ‖current (C.spacing 0 : ℂ) 𝔟.hG
      (fun μ x ↦ if (μ, x) ∈ bondsIn (ℓ.chainNbhd P 𝒳 2) then V μ x else 1) b.1 b.2‖ ≤ α
  /-- (b): the form `𝔞` near `𝒲₂`, off which `V = 1`. -/
  isSurfaceMove :
    IsSurfaceMove G (ℓ.chainNbhd P 𝒳 2) (ℓ.surfaceSites P 𝒳 Y 𝔟.eMc) (P.oldOrder n) β r V A
  /-- (c): the forms of `𝕁'₂` over `V`. -/
  isFormOf : F.IsFormOf G (C.spacing 0 : ℂ) V
    (ℓ.surfaceSites P 𝒳 Y 𝔟.eMc ∩ ℓ.chainOuterRegion P 𝒳) fun b ↦ J₂ b.1.1 b.1.2
  /-- (c): their five numbers, in the units of the old sequence. -/
  isOfUnitSizeOn : F.IsOfUnitSizeOn (h𝒳.chainOldSeq hL) V
    (ℓ.surfaceSites P 𝒳 Y 𝔟.eMc ∩ ℓ.chainOuterRegion P 𝒳) β γ

/-- **The forms of the source `𝔧'` in the frame** (Core, the proof of `lem:cut-source-size`:
"together, `𝔧' = D^*K + Dψ + p`"), over the configuration `e^{ia₀𝔞}V` on the set `X`: the forms of
the parts with the function `θ`, and the part with the averages. -/
def cutSourceForms (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)
    (X : Finset (Site C.size)) (θ θ₁ : Site C.size → ℝ) (V : Config N C.size)
    (A J₂ : Form1 N C.size) (F : SecondEntryForms N C.size) : SecondEntryForms N C.size :=
  (SecondEntryForms.surfaceSource 𝔟.hG θ V A F).withConfig (C.spacing 0 : ℂ)
      (expMul (C.spacing 0 : ℂ) A V) X (fun b ↦ (θ b.1.2 : ℂ) ^ 2 •
          current (C.spacing 0 : ℂ) 𝔟.hG (expMul (C.spacing 0 : ℂ) A V) b.1.1 b.1.2 +
        ((θ b.1.2 : ℂ) * (1 - θ b.1.2)) • J₂ b.1.1 b.1.2) +
    .ofP (h𝒳.pairSource 𝔟 hL θ θ₁ (expMul (C.spacing 0 : ℂ) A V) 0)

variable {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}
  {X : Finset (Site C.size)} {θ θ₁ : Site C.size → ℝ} {V : Config N C.size}
  {A J₂ : Form1 N C.size} {F : SecondEntryForms N C.size} {β α r γ : ℝ}

/-- **The second entry of the forms is the source at the pair of the frame** (Core, the proof of
`lem:cut-source-size`), whose second entry is `θJ' + (1 - θ)𝕁'₂`, at the interior bonds of `X`. -/
theorem secondEntry_cutSourceForms {b : Fin 4 × Site C.size} (hb : b ∈ innerBondsIn X) :
    h𝒳.pairSource 𝔟 hL θ θ₁ (expMul (C.spacing 0 : ℂ) A V) (fun μ x ↦
        (θ x : ℂ) • current (C.spacing 0 : ℂ) 𝔟.hG (expMul (C.spacing 0 : ℂ) A V) μ x +
          (1 - θ x : ℂ) • J₂ μ x) b.1 b.2 =
      (h𝒳.cutSourceForms 𝔟 hL X θ θ₁ V A J₂ F).secondEntry (C.spacing 0 : ℂ)
        (expMul (C.spacing 0 : ℂ) A V) b.1 b.2 := by
  have h := SecondEntryForms.apply_eq_secondEntry_withConfig
    (F := SecondEntryForms.surfaceSource 𝔟.hG θ V A F) (a := (C.spacing 0 : ℂ))
    (U := expMul (C.spacing 0 : ℂ) A V) (J := fun b ↦ (θ b.1.2 : ℂ) ^ 2 •
        current (C.spacing 0 : ℂ) 𝔟.hG (expMul (C.spacing 0 : ℂ) A V) b.1.1 b.1.2 +
      ((θ b.1.2 : ℂ) * (1 - θ b.1.2)) • J₂ b.1.1 b.1.2) hb
  rw [pairSource_cutEntry_apply]
  refine (congrArg (· + _) h).trans ?_
  simp only [cutSourceForms, SecondEntryForms.secondEntry, SecondEntryForms.add_K,
    SecondEntryForms.add_ψ, SecondEntryForms.add_p, SecondEntryForms.ofP_K, SecondEntryForms.ofP_ψ,
    SecondEntryForms.ofP_p, add_zero, Pi.add_apply]
  abel

/-- **The forms of the source vanish beyond `11M_ca_h` from `𝒲₂`** (Core, the proof of
`lem:cut-source-size`, "The bound"). -/
theorem cutSourceForms_eq_zero (he : 1 ≤ 𝔟.eMc) (hθ : ℓ.IsChainCut P 𝒳 𝔟.eMc θ θ₁)
    {x : Site C.size}
    (hx : x ∉ siteNbhd (ℓ.chainNbhd P 𝒳 2) (11 * (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n))) :
    (∀ μ ν, (h𝒳.cutSourceForms 𝔟 hL X θ θ₁ V A J₂ F).K μ ν x = 0) ∧
      (h𝒳.cutSourceForms 𝔟 hL X θ θ₁ V A J₂ F).ψ x = 0 ∧
        ∀ μ, (h𝒳.cutSourceForms 𝔟 hL X θ θ₁ V A J₂ F).p μ x = 0 := by
  have hρ : 0 < C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n :=
    Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  replace hx {c : ℕ} (hc : c ≤ 11) :
      x ∉ siteNbhd (ℓ.chainNbhd P 𝒳 2) (c * (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)) := fun h ↦
    hx (siteNbhd_mono subset_rfl (Nat.mul_le_mul_right _ hc) h)
  have hz (z : Site C.size) (hd : d1 x z ≤ 1) := hθ.surfaceSource_eq_zero (hG := 𝔟.hG) (V := V)
    (A := A) (F := F) (x := z) fun h ↦ hx (c := 8) (by norm_num) (by
      obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 h
      exact mem_siteNbhd.2 ⟨w, hw, (dinf_triangle x z w).trans
        ((add_le_add ((dinf_le_d1 _ _).trans hd) hzw).trans (by omega))⟩)
  have h₀ := hz x (by simp [Transports.d1_self])
  have hθx := hθ.eq_zero x (hx (by norm_num))
  refine ⟨fun μ ν ↦ ?_, ?_, fun μ ↦ ?_⟩
  · simpa [cutSourceForms] using h₀.1 μ ν
  · simpa [cutSourceForms] using h₀.2.1
  · rw [cutSourceForms, SecondEntryForms.add_p, Pi.add_apply, Pi.add_apply,
      SecondEntryForms.withConfig_p_eq_zero (fun _ ↦ by simp [hθx])
        fun z hd ↦ ⟨(hz z hd).1, (hz z hd).2.1⟩, SecondEntryForms.ofP_p,
      pairSource_apply_eq_zero hθ he (hx (by norm_num)), add_zero]

/-- The size of the parts with the function `θ` over the configuration of the pair. -/
theorem IsCutSourceData.isOfUnitSizeOn_withConfig (hGc : G.carrier ≤ G.complexified)
    (H : h𝒳.IsCutSourceData 𝔟 hL Y θ θ₁ V A J₂ F β α r γ) (he : 1 ≤ 𝔟.eMc)
    (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hr : 0 ≤ r)
    (hr' : r ≤ 1 / (48 * √N)) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hX : X ⊆ (C.pi n ℓ.ord_le).unionSites Y) (hXW : X ⊆ ℓ.linkSupport) :
    ((SecondEntryForms.surfaceSource 𝔟.hG θ V A F).withConfig (C.spacing 0 : ℂ)
      (expMul (C.spacing 0 : ℂ) A V) X (fun b ↦ (θ b.1.2 : ℂ) ^ 2 •
          current (C.spacing 0 : ℂ) 𝔟.hG (expMul (C.spacing 0 : ℂ) A V) b.1.1 b.1.2 +
        ((θ b.1.2 : ℂ) * (1 - θ b.1.2)) • J₂ b.1.1 b.1.2)).IsOfUnitSizeOn (h𝒳.chainOldSeq hL)
      (expMul (C.spacing 0 : ℂ) A V) X β
        (7 * (17 * (1029 * N * r + (C.L : ℝ) ^ 3 * α) + 9 * γ)) := by
  classical
  have hN : (1 : ℝ) ≤ √N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.pos N)
  have hr₁ : r ≤ 1 / 32 := hr'.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hS : 0 ≤ 17 * (1029 * N * r + (C.L : ℝ) ^ 3 * α) + 9 * γ := by positivity
  have hF := h𝒳.isFormOf_surfaceSource 𝔟 hL hGc he H.isChainCut hY H.isSurfaceMove H.isFormOf hX
  have hs := isOfUnitSizeOn_surfaceSource (h𝒳 := h𝒳) (hL := hL) hGc he H.isChainCut H.mem_Icc
    H.abs_sub_le hY hβ₀ hβ₁ hr hr' hα hγ H.isSurfaceMove (fun b hb ↦ (ite_eq_left hb).symm)
    (fun b hb ↦ ite_eq_right hb) (fun j b hb hbX ↦ H.current_le j b hb (hXW hbX)) H.isOfUnitSizeOn hX
  have hρ := twentyEight_mul_pow_le hL he (P.oldOrder n)
  have hL₁ : 1 ≤ C.L ^ P.oldOrder n := Nat.one_le_pow _ _ C.L_pos
  intro x hx
  by_cases hnear : ∃ z, d1 x z ≤ C.L ^ (h𝒳.chainOldSeq hL).toDomSeq.sc x ∧
      z ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (7 * (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n))
  · -- near the surface the two backgrounds are close
    obtain ⟨z, hxz, hz⟩ := hnear
    obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 hz
    have hsc := h𝒳.sc_le_oldOrder hL 𝔟.eMc_add_two_le hxz (siteNbhd_mono subset_rfl (by omega) hz)
    have hpow := Nat.pow_le_pow_right C.L_pos hsc
    have hclose := SecondEntryForms.areCloseBackgrounds_sc (D := h𝒳.chainOldSeq hL) (X := X)
      (U' := expMul (C.spacing 0 : ℂ) A V) hr hr₁ (fun b _ ↦ H.isSurfaceMove.isGField _ _)
      (fun _ _ ↦ rfl) (x := x) (c := A) fun b hb hxb ↦ by
        refine (mul_le_mul_of_nonneg_right (C.spacing_monotone hsc) (norm_nonneg _)).trans
          (H.isSurfaceMove.mul_norm_le hr (mem_inter.2 ⟨hX (mem_bondsIn.1 hb).1,
            mem_siteNbhd.2 ⟨w, hw, ?_⟩⟩) b.1)
        have h₁ := (dinf_comm b.2 x).trans_le ((dinf_le_d1 _ _).trans (hxb.trans hpow))
        have h₂ := (dinf_le_d1 _ _).trans (hxz.trans hpow)
        have h₃ := dinf_triangle b.2 x w
        have h₄ := dinf_triangle x z w
        omega
    refine ((hs x hx).withConfig hF hclose ((h𝒳.chainOldSeq hL).toDomSeq.sc_le x) (by positivity)
      hS hβ₀ hβ₁).mono_const (mul_le_mul_of_nonneg_right ?_ hS)
    linarith
  · push Not at hnear
    have hz (z : Site C.size) (hd : d1 x z ≤ C.L ^ (h𝒳.chainOldSeq hL).toDomSeq.sc x) :=
      H.isChainCut.surfaceSource_eq_zero (hG := 𝔟.hG) (V := V) (A := A) (F := F) (hnear z hd)
    have hθx := H.isChainCut.eq_zero x fun h ↦
      hnear x (by simp [Transports.d1_self]) (siteNbhd_mono subset_rfl (by omega) h)
    refine SecondEntryForms.isOfSizeOn_singleton_of_eq_zero (by positivity)
      (fun z hd ↦ ⟨(hz z hd).1, (hz z hd).2.1⟩) fun μ ↦
        SecondEntryForms.withConfig_p_eq_zero (fun _ ↦ by simp [hθx]) fun z hd ↦ ?_
    have h := hz z (hd.trans (Nat.one_le_pow _ _ C.L_pos))
    exact ⟨h.1, h.2.1⟩

end AreSmallOld

/-- **The five numbers of the source of the third field** (Core `lem:cut-source-size`, "Together, …
whose five numbers, formed with the units of the old sequence, are at most `C(α₀ + r + γ_c)`"), for
a constant `a > 0` which depends on `L` and `G` only.  The estimate `R³‖μ‖_∞ ≤ C_μr` of the lifts is
the hypothesis `Label.HasLiftEstimate`. -/
theorem exists_isOfUnitSizeOn_cutSourceForms [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] {L : ℕ} (hL₃ : 3 ≤ L) :
    ∃ a > 0, ∀ {Cμ r₀ : ℝ} (_ : HasLiftEstimate G L Cμ r₀) (_ : 0 ≤ Cμ)
      {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx} (_ : C.L = L)
      {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L} (_ : 1 ≤ 𝔟.eMc)
      (_ : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) {X : Finset (Site C.size)}
      (_ : X ⊆ (C.pi n ℓ.ord_le).unionSites Y) (_ : X ⊆ ℓ.linkSupport) {θ θ₁ : Site C.size → ℝ} {V : Config N C.size}
      {A J₂ : Form1 N C.size} {F : SecondEntryForms N C.size} {β α r γ : ℝ} (_ : 0 ≤ β)
      (_ : β ≤ 1) (_ : 0 ≤ α) (_ : 0 ≤ r) (_ : 0 ≤ γ) (_ : r ≤ a) (_ : r ≤ r₀)
      (_ : h𝒳.IsCutSourceData 𝔟 hL Y θ θ₁ V A J₂ F β α r γ),
      (h𝒳.cutSourceForms 𝔟 hL X θ θ₁ V A J₂ F).IsOfUnitSizeOn (h𝒳.chainOldSeq hL)
        (expMul (C.spacing 0 : ℂ) A V) X β (cutSourceFormsConst N L Cμ * (α + r + γ)) := by
  obtain ⟨a, ha, hQ⟩ := exists_isOfUnitSizeOn_pairSource_zero G hL₃
  have hN : (0 : ℝ) < √N := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  refine ⟨min a (1 / (48 * √N)), by positivity, fun {Cμ r₀} hμ hCμ {C n ℓ P 𝒳 Y} hCL {h𝒳 𝔟 hL} he hY
    {X} hX hXW {θ θ₁ V A J₂ F β α r γ} hβ₀ hβ₁ hα hr hγ hra hr₀ H ↦ ?_⟩
  have h₁ := H.isOfUnitSizeOn_withConfig G.carrier_le_complexified he hY hβ₀ hβ₁ hr
    (hra.trans (min_le_right _ _)) hα hγ hX hXW
  have h₂ := hQ hCL h𝒳 𝔟 hL he hY H.isChainCut H.mem_Icc H.mem_Icc' hr
    (hra.trans (min_le_left _ _)) (mul_nonneg hCμ hr) H.isSurfaceMove
    (hμ hCL h𝒳 𝔟 hL he hY hr hr₀ H.isSurfaceMove) (U := expMul (C.spacing 0 : ℂ) A V) hX
  refine (h₁.add h₂).mono_const ?_
  rw [cutSourceFormsConst, hCL]
  have hN' : (0 : ℝ) ≤ N := N.cast_nonneg
  have hL' : (0 : ℝ) ≤ (L : ℝ) ^ 3 := by positivity
  have h₃ : 0 ≤ (N : ℝ) * α := by positivity
  have h₄ : 0 ≤ (N : ℝ) * γ := by positivity
  have h₅ : 0 ≤ (L : ℝ) ^ 3 * r := by positivity
  have h₆ : 0 ≤ (L : ℝ) ^ 3 * γ := by positivity
  have h₇ : 0 ≤ (N : ℝ) * Cμ * α := by positivity
  have h₈ : 0 ≤ (N : ℝ) * Cμ * γ := by positivity
  nlinarith

end Label

end CoreLean.WilsonLoop
