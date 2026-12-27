module

public import CoreLean.WilsonLoop.Core.CentredMinimiserSlice
public import CoreLean.WilsonLoop.Core.ComplexComparisonAction
public import CoreLean.WilsonLoop.Core.OldRegionWeight

/-!
# The actions of two minimisers near regular data

The estimate of `Core/CentredMinimiserSlice.lean` for two minimisers about regular data with a
constant `ε`, at complex data which are moves of these data of the size `C_dε`, for the brackets of
`lem:wilson-tail-complex` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`).  On a polydisc of the
radius `4C_dε` each of the two actions is within `C ε² s` of that of the centre, where `s` bounds
the weighted number `w₀ ∑_x (a₀/a_i)⁴` of the plaquettes, `i` the layer of `x`.  So a bound
`B ε² s e^{-4x}` for the difference at real data gives the bound `C (1 + B) ε² s e^{-x}` at the
complex data.

## Main definitions and statements

* `CoreLean.WilsonLoop.DomainSeq.IsCentredMinimiserNear`: a minimiser at complex data near regular
  data.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_plaquetteActionOn_sub_le_of_real`

## References

* Core, `lem:wilson-tail-complex`, `lem:holomorphic-estimates`(v), `lem:weighted-action`,
  `def:chain-pair`(ii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}
  {Kd : BackgroundFieldNumbers}

/-- **A minimiser at complex data near regular data** (Core, `lem:wilson-tail-complex`,
`def:chain-pair`(ii)): the sequence `D` fits the numbers `K`, `W` is a support, `Z` is a centre at
the data `V₀`, formed with any radius, and `V₀` are regular on `W` with the constant `ε`.  The
minimiser about `Z` is defined at the complex data `V`, which are a move of `V₀` by at most `C_dε`
on a set `T` of bonds.  This set contains the bonds of the layers in `W`, which are the ones that
matter. -/
structure DomainSeq.IsCentredMinimiserNear (K : MinimiserConstants G r L)
    (Kd : BackgroundFieldNumbers) {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    [NeZero R] (D : DomainSeq S e he R) (hr : G.IsLogRadius r) (hG : G.LieInput)
    (W : Finset (Site S.size))
    (T : ∀ i, i ≤ S.k → Finset (Fin 4 × Site (S.cellNum i))) (ε : ℝ) (V₀ : Data G S)
    (Z : MinimiserCentre G S) (V : ComplexData N S) : Prop where
  /-- The sequence fits `K`. -/
  fits : K.Fits D
  /-- The blocks are large. -/
  mul_le : L * K.R₂ * K.M₁ ≤ S.L ^ e
  /-- The separation of the domains. -/
  le_R : 27 ≤ R
  /-- `W` is a support. -/
  support : ∃ (heM₁ : K.eM₁ ≤ S.mT + S.k) (W' : D.Support K.eM₁ heM₁ K.R₂), W'.sites = W
  /-- The data `V₀` are regular. -/
  regular : IsRegularData hr D W V₀ ε
  /-- `Z` is a centre at `V₀`. -/
  centre : ∃ ε', D.IsCentreAt hr hG W K.a₀v K.a₁v Kd ε' V₀ Z
  /-- `T` contains the bonds of the layers in `W`. -/
  layerBonds_subset : ∀ i (hi : i ≤ S.k), D.layerBonds i hi ∩ S.bondsWithin i hi W ⊆ T i hi
  /-- The complex data are near `V₀`. -/
  move : ∀ i (hi : i ≤ S.k), G.IsMoveOn (T i hi) (V₀.toComplex i) (Kd.Cd * ε) (V i)
  /-- The minimiser about `Z` is defined at `V`.  This does not follow from `move`: the centre may
  be formed with a radius other than `C_dε`, on which the value does not depend
  (`DomainSeq.centredMinimiser_eq_of_radius`), but the domain does. -/
  defined : D.IsCentredMinimiserDefined hG W K.a₀v Z V

/-- **The actions of two minimisers at complex data near regular data** (Core,
`lem:wilson-tail-complex`, `lem:holomorphic-estimates`(v)): there are `c > 0`, `C ≥ 1` and `ϱ`,
depending on the numbers of `thm:minimiser` and `thm:background-field` only, with the following
property.  Let `V₁`, `V₂` be complex data within `C_dε`, `0 < ε ≤ c`, of data `V₀₁`, `V₀₂` which are
regular with the constant `ε` for two sequences `D₁`, `D₂` and supports `W₁`, `W₂`
(`DomainSeq.IsCentredMinimiserNear`), where `RM ≥ ϱ` for both sequences.

Let `ζ`, `|ζ| ≤ w₀`, be a weight of the plaquettes in `Y ⊆ W₁ ∩ W₂` which vanishes unless the base
point lies in `Q`, and let `w₀ ∑_{x ∈ Q} (a₀/a_i)⁴ ≤ s` for the layers `i` of `x` in `D₁` and in
`D₂`.  If for all real data within `4C_dε` of `V₀₁`, `V₀₂` which agree where the given data do
(`IsRealPairNear`) and which are regular with the constant `Cε` the actions of the minimal
configurations in the axial gauge differ by at most `B ε² s e^{-4x}`, then those of the minimisers
at `V₁` and `V₂` differ by at most `C (1 + B) ε² s e^{-x}`. -/
theorem HasSupportMovedMinimiser.exists_norm_plaquetteActionOn_sub_le_of_real
    [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ c C ϱ : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ {S : Scales}, 2 ≤ S.mT →
      ∀ {e₁ e₂ : ℕ} {he₁ : e₁ ≤ S.mT} {he₂ : e₂ ≤ S.mT} {R₁ R₂ : ℕ} [NeZero R₁] [NeZero R₂]
        {D₁ : DomainSeq S e₁ he₁ R₁} {D₂ : DomainSeq S e₂ he₂ R₂},
      ϱ ≤ ((R₁ * S.L ^ e₁ : ℕ) : ℝ) → ϱ ≤ ((R₂ * S.L ^ e₂ : ℕ) : ℝ) →
      ∀ {W₁ W₂ : Finset (Site S.size)} {T₁ T₂ : ∀ i, i ≤ S.k → Finset (Fin 4 × Site (S.cellNum i))}
        {ε : ℝ}, 0 < ε → ε ≤ c →
      ∀ {V₀₁ V₀₂ : Data G S} {Z₁ Z₂ : MinimiserCentre G S} {V₁ V₂ : ComplexData N S},
      D₁.IsCentredMinimiserNear K Kd hr hG W₁ T₁ ε V₀₁ Z₁ V₁ →
      D₂.IsCentredMinimiserNear K Kd hr hG W₂ T₂ ε V₀₂ Z₂ V₂ →
      ∀ {Y Q : Finset (Site S.size)}, Y ⊆ W₁ → Y ⊆ W₂ →
      ∀ {ζ : Site S.size × Fin 4 × Fin 4 → ℝ} {w₀ s : ℝ}, 0 ≤ w₀ →
      (∀ p ∈ plaquettesIn Y, |ζ p| ≤ w₀) → (∀ p ∈ plaquettesIn Y, ζ p ≠ 0 → p.1 ∈ Q) →
      w₀ * ∑ x ∈ Q, (S.spacing 0 / S.spacing (D₁.toDomSeq.sc x)) ^ 4 ≤ s →
      w₀ * ∑ x ∈ Q, (S.spacing 0 / S.spacing (D₂.toDomSeq.sc x)) ^ 4 ≤ s →
      ∀ {B x : ℝ}, 0 ≤ B → 0 ≤ x →
      (∀ V₁' V₂' : Data G S,
        IsRealPairNear T₁ T₂ V₀₁ V₀₂ V₁ V₂ (4 * (Kd.Cd * ε)) V₁' V₂' →
        IsRegularData hr D₁ W₁ V₁' (C * ε) → IsRegularData hr D₂ W₂ V₂' (C * ε) →
        ∀ U₁ U₂ : GField G S.size,
          IsMinimal hr D₁ W₁ hG K.a₀v V₁' (restrict W₁ U₁) →
          IsMinimal hr D₂ W₂ hG K.a₀v V₂' (restrict W₂ U₂) →
          D₁.IsAxialGaugeOn W₁ (TransportRule.mean S hr hG) hr V₁' (restrict W₁ U₁) →
          D₂.IsAxialGaugeOn W₂ (TransportRule.mean S hr hG) hr V₂' (restrict W₂ U₂) →
          ‖plaquetteActionOn Y ζ U₁.toConfig - plaquetteActionOn Y ζ U₂.toConfig‖ ≤
            B * ε ^ 2 * s * Real.exp (-(4 * x))) →
      ‖plaquetteActionOn Y ζ (D₁.centredMinimiser hG W₁ Z₁ V₁) -
          plaquetteActionOn Y ζ (D₂.centredMinimiser hG W₂ Z₂ V₂)‖ ≤
        C * (1 + B) * ε ^ 2 * s * Real.exp (-x) := by
  obtain ⟨c₁, C₁, ϱ, hc₁, hC₁, H⟩ := hS.exists_isMinimiserPolydisc hK
  have hCd := Kd.one_le_Cd
  have hCd' : 0 < Kd.Cd' := by linarith [Kd.one_add_four_mul_Cd_le]
  have hCd₀ : 0 < Kd.Cd := by linarith
  have hB₃ := K.B₃_nonneg
  have ha₁ := K.a₁v_pos
  let t₀ := C₁ * (4 * Kd.Cd)
  have ht₀ : 1 ≤ t₀ := by
    have : 1 * (4 * 1) ≤ C₁ * (4 * Kd.Cd) := by gcongr
    exact le_trans (by norm_num) this
  let α₀ := (L : ℝ) ^ 2 * K.B₃
  have hα₀ : 0 ≤ α₀ := by positivity
  let A₀ := 504 * (t₀ * (Real.sqrt N * α₀ + 160 * t₀))
  have hA₀ : 0 ≤ A₀ := by positivity
  let c := min (c₁ / 4) (min (K.a₁v / Kd.Cd')
    (min (1 / (512 * (Real.sqrt N * α₀ + 1))) (min (1 / (16384 * t₀)) (K.a₁v / (4 * C₁)))))
  refine ⟨c, max (4 * C₁) (5 * (A₀ + 1)), ϱ, by positivity, le_max_of_le_left (by linarith), ?_⟩
  intro S hmT e₁ e₂ he₁ he₂ R₁ R₂ _ _ D₁ D₂ hϱ₁ hϱ₂ W₁ W₂ T₁ T₂ ε hε hεc V₀₁ V₀₂ Z₁ Z₂ V₁ V₂ hV₁ hV₂
    Y Q hY₁ hY₂ ζ w₀ s hw₀ hζ hQ hs₁ hs₂ B x hB hx hreal
  obtain ⟨h₁, h₂⟩ := le_min_iff.1 hεc
  obtain ⟨h₂, h₃⟩ := le_min_iff.1 h₂
  obtain ⟨h₃, h₄⟩ := le_min_iff.1 h₃
  rw [le_div_iff₀' hCd'] at h₂
  obtain ⟨h₄, h₅⟩ := le_min_iff.1 h₄
  rw [le_div_iff₀ (by positivity)] at h₃ h₄
  rw [le_div_iff₀' (by positivity)] at h₅
  have hs₀ : 0 ≤ s := le_trans (mul_nonneg hw₀ (sum_nonneg fun x _ ↦ by positivity)) hs₁
  -- each centre with the radius `4 C_d ε`, and the crude bound about it
  have key {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
      (hϱ : ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ)) {W : Finset (Site S.size)}
      {T : ∀ i, i ≤ S.k → Finset (Fin 4 × Site (S.cellNum i))} {V₀ : Data G S}
      {Z : MinimiserCentre G S} {V : ComplexData N S}
      (hV : D.IsCentredMinimiserNear K Kd hr hG W T ε V₀ Z V) (hY : Y ⊆ W)
      (hs : w₀ * ∑ x ∈ Q, (S.spacing 0 / S.spacing (D.toDomSeq.sc x)) ^ 4 ≤ s) :
      ∃ Z' : MinimiserCentre G S, Z'.data = V₀ ∧
        D.IsMinimiserPolydisc hr hG W K.a₀v K.a₁v Z' (4 * (Kd.Cd * ε)) (t₀ * ε) (4 * C₁ * ε) ∧
        D.centredMinimiser hG W Z V = D.centredMinimiser hG W Z' V ∧
        ∀ {H w U}, D.IsSmoothLayerMove G W Z'.field.toConfig (fun _ ↦ t₀ * ε) H w U →
          ‖plaquetteActionOn Y ζ U - plaquetteActionOn Y ζ Z'.field.toConfig‖ ≤ A₀ * ε ^ 2 * s := by
    obtain ⟨hD, hM, hR, ⟨heM₁, W, rfl⟩, hV₀, ⟨ε', hZ⟩, hT, hV, hdef⟩ := hV
    let Z' : MinimiserCentre G S := ⟨V₀, Z.field, Kd.Cd * (4 * ε), Kd.B₆⟩
    have h := H hmT hD hϱ hM hR W (ε := 4 * ε) (by positivity) (by linarith)
      (hV₀.mono (by linarith)) (Z := Z') ⟨rfl, hZ.restrict_field, rfl, rfl⟩ (ρ := 4 * (Kd.Cd * ε))
      (by positivity) (by linarith)
    have hmv (i) (hi : i ≤ S.k) := (hV i hi).mono (hT i hi) le_rfl
    refine ⟨Z', rfl, ?_, DomainSeq.centredMinimiser_eq_of_radius (Z := Z) (Z' := Z') (V := V)
      hZ.data_eq rfl
      hdef (h.defined fun i hi ↦ (hmv i hi).mono subset_rfl (le_mul_of_one_le_left (by positivity)
        (by norm_num))), fun {H w U} hU ↦ ?_⟩
    · rw [show t₀ * ε = C₁ * (4 * (Kd.Cd * ε)) by simp only [t₀]; ring,
        show 4 * C₁ * ε = C₁ * (4 * ε) by ring]
      exact h
    have hreg : restrict W.sites Z.field ∈ regularFields D W.sites hG (K.B₃ * ε) :=
      hZ.restrict_field ▸ (hK.minimiserHyp hD W).axialMinimiser_mem_regularFields _ hε.le
        (Kd.le_of_Cd'_mul_le hε.le h₂) hV₀
    have hsq : Real.sqrt N * (α₀ * ε) ≤ 1 / 512 := by nlinarith [hε]
    refine (hU.norm_plaquetteActionOn_sub_le hY (w₀ := fun _ ↦ w₀) (fun _ ↦ hw₀) hζ hQ
      (α := fun _ ↦ α₀ * ε) (fun _ _ ↦ by positivity) (fun _ _ ↦ hsq) (fun p hp _ ↦ ?_)
      (fun _ _ ↦ by positivity) fun _ _ ↦ by linarith).trans ?_
    · have := D.plaqDev_extend_le_of_mem_regularFields_sc hG (by positivity) hreg Z.field
        (plaquettesIn_mono hY hp)
      rw [extend_restrict] at this
      refine this.trans_eq ?_
      rw [hD.L_eq]
      ring
    · rw [← mul_sum, ← mul_sum]
      calc _ = A₀ * ε ^ 2 * (w₀ * ∑ x ∈ Q,
            (S.spacing 0 / S.spacing (D.toDomSeq.sc x)) ^ 4) := by ring
        _ ≤ _ := by gcongr
  obtain ⟨Z₁', hd₁, hP₁, he₁', hm₁⟩ := key hϱ₁ hV₁ hY₁ hs₁
  obtain ⟨Z₂', hd₂, hP₂, he₂', hm₂⟩ := key hϱ₂ hV₂ hY₂ hs₂
  have hle : (A₀ * ε ^ 2 * s) ≤ (A₀ + B) * ε ^ 2 * s := by
    gcongr
    linarith
  have hreg {a : ℝ} (h : a ≤ 4 * C₁ * ε) : a ≤ max (4 * C₁) (5 * (A₀ + 1)) * ε :=
    h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le)
  -- the axial minimiser at regular data
  have hmin {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
      {W : Finset (Site S.size)} {T : ∀ i, i ≤ S.k → Finset (Fin 4 × Site (S.cellNum i))}
      {V₀ : Data G S} {Z : MinimiserCentre G S} {V : ComplexData N S}
      (hV : D.IsCentredMinimiserNear K Kd hr hG W T ε V₀ Z V) {V' : Data G S}
      (hr' : IsRegularData hr D W V' (4 * C₁ * ε)) {U : GField G S.size}
      (hU : restrict W U = axialMinimiser hr D W hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V') :
      IsMinimal hr D W hG K.a₀v V' (restrict W U) ∧
        D.IsAxialGaugeOn W (TransportRule.mean S hr hG) hr V' (restrict W U) := by
    obtain ⟨_, W, rfl⟩ := hV.support
    have H := (hK.minimiserHyp hV.fits W).toMinimiserUniquenessHyp
    rw [hU]
    exact ⟨H.isMinimal_axialMinimiser _ (hr'.mono h₅), H.isAxialGaugeOn_axialMinimiser _
      (hr'.mono h₅)⟩
  rw [he₁', he₂']
  subst hd₁ hd₂
  refine (norm_plaquetteActionOn_centredMinimiser_sub_le hP₁ hP₂ (by positivity)
    hV₁.layerBonds_subset hV₂.layerBonds_subset
    (fun i hi ↦ (hV₁.move i hi).mono subset_rfl (by linarith))
    (fun i hi ↦ (hV₂.move i hi).mono subset_rfl (by linarith)) hY₁ hY₂ hx
    (m := (A₀ + B) * ε ^ 2 * s) (fun h ↦ (hm₁ h).trans hle) (fun h ↦ (hm₂ h).trans hle)
    fun V₁' V₂' h hr₁ hr₂ U₁ U₂ hU₁ hU₂ ↦ (hreal V₁' V₂' h (hr₁.mono (hreg le_rfl))
      (hr₂.mono (hreg le_rfl)) U₁ U₂ (hmin hV₁ hr₁ hU₁).1 (hmin hV₂ hr₂ hU₂).1
      (hmin hV₁ hr₁ hU₁).2 (hmin hV₂ hr₂ hU₂).2).trans ?_).trans ?_
  · gcongr
    linarith
  · have : 5 * (A₀ + B) ≤ max (4 * C₁) (5 * (A₀ + 1)) * (1 + B) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
      nlinarith [mul_nonneg hA₀ hB]
    calc _ = 5 * (A₀ + B) * ε ^ 2 * s * Real.exp (-x) := by ring
      _ ≤ _ := by gcongr

end CoreLean.WilsonLoop
