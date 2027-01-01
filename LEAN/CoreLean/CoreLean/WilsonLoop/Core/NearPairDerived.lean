module

public import CoreLean.NearDerivTrivial
public import CoreLean.WilsonLoop.Core.NearPairExpansion
public import CoreLean.WilsonLoop.Core.NearPairJoin
public import CoreLean.WilsonLoop.Core.RegularValues
public import CoreLean.WilsonLoop.Core.SmoothPairSpace
public import CoreLean.WilsonLoop.Core.StepClass

/-!
# Near pairs over the gauge field `1` are derived pairs

Supplement `lem:free-field-pairs` over the trivial pair, for the pairs `(e^{ia₀A}, J)` near the
trivial pair which the expansion of Supplement `lem:cell-identity` reads: with a field `A` and a
second entry `J` of a small size (`IsNearSize`), the pair with the gauge field `1` lies in the sets
`𝔓_j(X̂)` of Core `def:derived-terms`. The size depends on the numbers only, not on the torus, the
frame, the scale or the domain.

## Main statements

* `exists_pairSpaceRep_nearPair`: the near pairs are representatives of `𝔘^c_j(X; α₀, α₁)` with the
  real part `1`, on every sequence of domains, with a uniform size (Core
  `prop:space-stability`(ii)).
* `StepFrame.HasClass.exists_nearPair_mem_derivedOver`: the near pairs are derived pairs, with a
  uniform size.

## Implementation notes

`exists_mem_pairSpace_of_isFieldOfSize` gives the near pairs in the space `pairSpace`, which hides
the real part of the representative; `derivedOver` asks that the real part be the gauge field of the
pair.

## References

* Supplement `lem:free-field-pairs`, `lem:cell-identity`.
* Core `def:derived-terms`, `def:pair-space`, `prop:space-stability`, `lem:cell-smooth`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages RetainedSmallField RetainedVariational PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- The values of a form transported along an equality of the sizes are values of the form. -/
theorem form1Cast_mem {n m : ℕ} (h : n = m) {s : Set Mat} {A : Form1 N n} (hA : ∀ μ x, A μ x ∈ s)
    (μ : Fin 4) (x : Site m) : Form1.cast h A μ x ∈ s := by
  subst h
  exact hA μ x

omit [NeZero N] in
/-- The links `e^{ia₀A}` of a near pair, read on the torus of a sequence of domains, are the links
of the configuration `e^{ia₀A}` on that torus, on the bonds of the closed union of the cells of
`X`. -/
theorem pairOnEquiv_nearPair_fst {C : CubeSystem} {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
    (D : DomainSeq C.toScales C.eM he R) (X : Finset (Site C.size)) (A J : Form1 N C.size) :
    (pairOnEquiv (D.ef_preimage_toTorus X) (nearPair (C.spacing 0 : ℂ) X A J)).1 =
      restrictSupport D.toSeqDom (fineSet D.toSeqDom (C.toTorus X))
        (expMul (aC D.toSeqDom) (Form1.cast D.size_eq_N0 A) 1) := by
  funext b
  obtain ⟨b, rfl⟩ := (bondsInEquivOfEq (D.ef_preimage_toTorus X)).surjective b
  rw [pairOnEquiv_apply_fst (D.ef_preimage_toTorus X), Equiv.symm_apply_apply]
  change _ = expU ((Complex.I * aC D.toSeqDom) •
    Form1.cast D.size_eq_N0 A b.1.1 (b.1.2.cast D.size_eq_N0)) * 1
  rw [mul_one, Form1.cast_apply_cast, aC, D.a0_toSeqDom]
  rfl

/-- A representative stays one if the second entry and the exponent `β_d` of the Hölder numbers
change: only the condition (iii) of Core `def:pair-space` on the second entry reads these. -/
private theorem pairSpaceRep_replace_second {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S}
    {δ : ℝ} {hδ : δ ∈ Set.Ioo (0 : ℝ) 1} {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} {a b : ℝ}
    {q q' : RetainedSmallField.PairOn (N := N) S X} {U A}
    (h : PairSpaceRep { Q with βd := δ, βd_pos := hδ.1, βd_lt_one := hδ.2 } j X a b a q U A)
    (he : q.1 = q'.1) (hJ : ∀ i, q'.2 i ∈ G.lieC)
    (hs : IsOfSize S hG Q.βd X (supportedConfigValue S (fineSet S X) U) j a (formValue S X q'.2)) :
    PairSpaceRep Q j X a b a q' U A := by
  rcases q with ⟨u, t⟩
  rcases q' with ⟨u', t'⟩
  obtain rfl : u = u' := he
  exact { h with second_mem := hJ, second_size := hs }

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **The near pairs are representatives over the gauge field `1`** (Core `prop:space-stability`(ii)
over the trivial pair, as in the proof of `lem:cell-smooth`, "The third order"): there is a size
`ρ`, which depends on `L`, the constants `P₀` and `α₀`, `α₁` only, such that on every
sequence of domains every pair `(e^{ia₀A}, J)` on `X` of the size `ρ` at a scale `j ≤ k` is, with
the real part `1`, a representative of `𝔘^c_j(X; α₀, α₁)`; and `a_j‖A‖_∞, a_j²‖∇A‖_∞ ≤ min(α₀, α₁)`
on the closed union of the cells of `X`. -/
theorem exists_pairSpaceRep_nearPair {L : ℕ} (hL : 28 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good)
    {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    ∃ ρ > 0, ∀ {C : CubeSystem} (P : PairSpaceParams N C G), C.L = L →
      P.setting.consts.SameNumbers P₀ → ∀ {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
      (D : DomainSeq C.toScales C.eM he R) {j : ℕ}, j ≤ C.k → ∀ {X : Finset (Site C.size)}
      {v : Form1 N C.size × Form1 N C.size}, IsNearSize G C.toScales X j P.βd ρ v →
      (sp D.toSeqDom.L D.toSeqDom.k j *
          sup1On D.toSeqDom (C.toTorus X) (Form1.cast D.size_eq_N0 v.1) ≤ min α₀ α₁ ∧
        sp D.toSeqDom.L D.toSeqDom.k j ^ 2 *
          supGradOn D.toSeqDom (C.toTorus X) 1 (Form1.cast D.size_eq_N0 v.1) ≤ min α₀ α₁) ∧
      ∃ A', PairSpaceRep
        (P.setting.pair.transport D.toSeqDom rfl rfl P.setting.pair.mc_le) j (C.toTorus X) α₀ α₁ α₀
        (pairOnEquiv (D.ef_preimage_toTorus X) (nearPair (C.spacing 0 : ℂ) X v.1 v.2))
        (restrictSupport D.toSeqDom (fineSet D.toSeqDom (C.toTorus X)) 1) A' := by
  by_cases hR : ∃ R : SeqDom, R.L = L
  case neg => exact ⟨1, one_pos, fun {C} _ e ↦ (hR ⟨C.seqDom, e⟩).elim⟩
  obtain ⟨R₀, rfl⟩ := hR
  obtain ⟨a, c, ha, hc, H⟩ := space_stability_ii G G.lieInput_of_compactSpace G.isClosed_mats
    G.isConnected_carrier R₀ P₀ hP₀
  have h₀ : 0 < min α₀ a := lt_min hα₀ ha
  have h₁ : 0 < min α₁ a := lt_min hα₁ ha
  have hmin : 0 < min (min α₀ a) (min α₁ a) := lt_min h₀ h₁
  refine ⟨min (min (min α₀ a) (min α₁ a) / 4) (c * min (min α₀ a) (min α₁ a) / 4),
    lt_min (by positivity) (by positivity), ?_⟩
  set ρ := min (min (min α₀ a) (min α₁ a) / 4) (c * min (min α₀ a) (min α₁ a) / 4)
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρm : 4 * ρ ≤ min (min α₀ a) (min α₁ a) := by
    linarith only [show ρ ≤ min (min α₀ a) (min α₁ a) / 4 from min_le_left _ _]
  have hρc : 4 * ρ ≤ c * min (min α₀ a) (min α₁ a) := by
    linarith only [show ρ ≤ c * min (min α₀ a) (min α₁ a) / 4 from min_le_right _ _]
  intro C P e hP he R _ D j hj X v hv
  have hX := D.ef_preimage_toTorus X
  have hone := one_value (N := N) D.toSeqDom (C.toTorus X)
  -- a small Hölder exponent for the move by the field alone
  obtain ⟨δ, hδ, hshift⟩ := hv.field.exists_isShiftOfSize_one hρ.le
  let Q := P.setting.pair.transport D.toSeqDom rfl rfl P.setting.pair.mc_le
  let Q' : PairSetting P.setting.hG D.toSeqDom :=
    { Q with βd := δ, βd_pos := hδ.1, βd_lt_one := hδ.2 }
  have hM := Q'.two_mul_mul_pow_mc_le (show 9 ≤ C.L by omega)
  obtain ⟨s₁, s₂, s₃, s₄, s₅⟩ := IsShiftOfSize.upstream_le D (U := (1 : SupportField G X))
    (by rwa [SupportField.toConfig_extend_one_one]) (by positivity)
  have hρα : 4 * ρ ≤ min α₀ α₁ := hρm.trans (min_le_min (min_le_left _ _) (min_le_left _ _))
  have hU₁ : supportedConfigValue D.toSeqDom (fineSet D.toSeqDom (C.toTorus X))
      ((1 : SupportField G X).toSupportedOfEq hX) = 1 := by
    rw [SupportField.supportedConfigValue_toSupportedOfEq hX, SupportField.toConfig_extend_one_one,
      Config.cast_one]
  refine ⟨⟨s₁.trans hρα, (hU₁ ▸ s₂).trans hρα⟩, ?_⟩
  have hm := (H D.toSeqDom Q' e hP P.setting.layer_ϱb.ge hM hj h₀.le h₁.le
    (min_le_right _ _) (min_le_right _ _)
    (trivial_pairSpaceRep G P.setting.hG G.isClosed_mats G.isConnected_carrier R₀ P₀ hP₀
      D.toSeqDom Q' e hP P.setting.layer_ϱb.ge hM j (C.toTorus X) _ _ (by positivity)
      (by positivity)) _ (form1Cast_mem D.size_eq_N0 hv.fst_mem) _ (fun y ↦ by
        rw [map_zero]
        exact GaugeGroup.lie_subset_lieC G.zero_mem_lie) hρc s₁ s₂ s₃ s₄ s₅).1
  refine ⟨_, (pairSpaceRep_replace_second (Q := Q) (hδ := hδ) hm ?_ (fun b ↦ hv.snd_mem _ _)
    ?_).mono (min_le_left _ _) (min_le_left _ _) (min_le_left _ _)⟩
  · rw [pairOnEquiv_nearPair_fst D]
    funext b
    change expU (Complex.I • ((a0 D.toSeqDom : ℂ) • _)) *
      supportedConfigValue D.toSeqDom (fineSet D.toSeqDom (C.toTorus X))
        (restrictSupport D.toSeqDom (fineSet D.toSeqDom (C.toTorus X)) (fun _ _ ↦ 1)) _ _ = _
    rw [hone, smul_smul]
    rfl
  · have hρ₀ : ρ ≤ min α₀ a := by linarith only [hρ, hρm.trans (min_le_left _ _)]
    obtain ⟨F, hF, hf⟩ := hv.entry.mono_const hρ₀
    have h := hF.divergenceFormsOn D (q := nearPair (C.spacing 0 : ℂ) X v.1 v.2) P.setting.hG hf
      h₀.le
    rw [Config.cast_one] at h
    rw [hone]
    exact ⟨h₀.le, _, _, _, h⟩

namespace StepFrame

/-- **Near pairs over the gauge field `1` are derived pairs** (Supplement `lem:free-field-pairs`
over the trivial pair): there is a size `ρ` such that for all frames with the conditions `HasClass`
and with the same numbers, every pair `(e^{ia₀A}, J)` of the size `ρ` at a scale `j + 1` on the
sites of a set `X` of cubes (a domain or not), with the gauge field `1`, is a pair of the set
`𝔓_{j+1}(X̂)` of the frame. The size is chosen before the cube system and the frame.

The set `Φ.Sp.derivedOver` asks a join to real pairs (`JoinedToReal`), which is constructed here
(`IsFreeField.joinedToReal_trivialRoot`). -/
theorem HasClass.exists_nearPair_mem_derivedOver {L : ℕ} (hL : 28 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good)
    {βd Br : ℝ} {mc : ℕ} {α₀ α₁ : ℝ} (ha : 0 < α₀) (ha' : 0 < α₁) :
    ∃ ρ > 0, ∀ {C : CubeSystem} (Φ : StepFrame C G), C.L = L → Φ.HasClass →
      Φ.Pd.HasNumbers P₀ βd Br mc → Φ.c.ᾱ₀ = α₀ → Φ.c.ᾱ₁ = α₁ →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (X : Finset (C.pi (j + 1) hj).Idx)
      {v : Form1 N C.size × Form1 N C.size},
      IsNearSize G C.toScales ((C.pi (j + 1) hj).unionSites X) (j + 1) βd ρ v →
      (nearPair (C.spacing 0 : ℂ) ((C.pi (j + 1) hj).unionSites X) v.1 v.2, 1) ∈
        Φ.Sp.derivedOver (j + 1) hj X := by
  obtain ⟨ρ, hρ, H⟩ := exists_pairSpaceRep_nearPair hL hP₀ ha ha'
  refine ⟨ρ, hρ, fun {C} Φ hCL hΦ hP h₀ h₁ {j} hj X {v} hv ↦ ?_⟩
  subst h₀ h₁
  rw [← hP.βd_eq] at hv
  obtain ⟨⟨hsup, hgrad⟩, A', hrep⟩ := H Φ.Pd hCL hP.sameNumbers Φ.D₀ hj hv
  have hn := hΦ.numbers (j + 1) hj
  have hCJ : 0 < Φ.ρ.CJ := zero_lt_one.trans_le hn.valid.one_le_CJ
  have hα₀ : Φ.c.ᾱ₀ ≤ _ / (2 * Φ.ρ.CJ) := hn.α₀_le.trans <|
    div_le_div_of_nonneg_left (hn.valid.ρ₀_nonneg 0) (by positivity) (by gcongr; norm_num)
  rw [hΦ.derivedOver_eq]
  exact derivedOver_subset_orbitOver (freeField_mem_derivedOver_trivialRoot (Q := Φ.Q₀)
    (A := Form1.cast Φ.D₀.size_eq_N0 v.1) hn.valid hα₀
    (trivialRoot_mem_stepRoots _ Φ.c.hG (k' := C.k) le_rfl) hj
    (fun μ x _ ↦ form1Cast_mem Φ.D₀.size_eq_N0 hv.fst_mem μ x) (hsup.trans hn.min_le)
    (hgrad.trans hn.min_le)
    (pairOnEquiv_nearPair_fst Φ.D₀ _ _ _) hrep)

end StepFrame

end CoreLean.WilsonLoop
