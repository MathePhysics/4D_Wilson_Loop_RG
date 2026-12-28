module

public import CoreLean.CollarDomain
public import CoreLean.LocalisedActionStatement
public import CoreLean.RetainedUnitFormTrivialReblock
public import CoreLean.WilsonLoop.Core.SupportStepData

@[expose] public section

/-!
# The setting of a step on a support as the setting of the localised action

Core (`BALABAN_CORE.tex`), `def:step-setting` on a support `W`: the sequence of domains of a step, the minimal configuration on `W`, and the Dirichlet
domain `Ω_D` of the old sequence (`SeqDom.collarDomain`) form a setting `StepGeometry` of `prop:localised-action`, with the region `Λ = 𝒪` and the
bonds `𝖻^*(𝒪)`.

* `DomainSeq.Support.near_one`: a support with the points within `Ma₁` of `Ω₁`, in the coordinates of the torus.
* `DomainSeq.Support.toStepGeometry`: the setting.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

open MultiscaleAverages Lattices SequenceIndex SequenceAverages RetainedGauge RetainedSmallField RetainedUnit RetainedVariational SeqDom

/-- **The support of the pairs of a step**: the sites within `Ma₁` of `Ω₁`. The core reads the pairs on the union of `Ω₁` and the cubes of `π₁` which touch it. -/
def _root_.CoreLean.Lattices.SeqDom.pairSupport (S : SeqDom) : Set (Site (SequenceAverages.N0 S)) :=
  {x | ∃ v ∈ S.Ω 1, dist (S.ef x) v ≤ ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 1}

namespace DomainSeq.Support

variable {N : ℕ} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} [NeZero R] {eM₁ : ℕ} {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ}

/-- A support which contains the sites within `Ma₁` of `Ω₁` contains the points within `Ma₁` of `Ω₁` on the torus. -/
theorem near_one {W : Finset (Site S.size)} (hW : ∀ x y, y ∈ D.Ω 1 → Blocks.dinf x y ≤ S.L ^ e * S.L → x ∈ W)
    (x : Site (SequenceAverages.N0 D.toSeqDom)) (v : Tor (ellT S.L S.mT)) (hv : v ∈ D.toSeqDom.Ω 1)
    (h : dist (D.toSeqDom.ef x) v ≤ ((S.L ^ e : ℕ) : ℝ) * sp S.L S.k 1) : x ∈ Site.cast D.size_eq_N0 '' (W : Set (Site S.size)) := by
  have h2 : ((S.L ^ e : ℕ) : ℝ) * sp S.L S.k 1 = ((S.L ^ e * S.L : ℕ) : ℝ) * eta S.L S.k := by
    rw [sp_eq_natCast_mul_eta, pow_one, Nat.cast_mul, mul_assoc]
  obtain ⟨y, hy, hzy⟩ := Scales.mem_toTorus.1 (D.mem_toSeqDom_Ω.1 hv)
  rw [h2, ef_eq_emb] at h
  exact Site.mem_image_cast.2 (hW _ y hy (Scales.dinf_le_of_dist_le hzy h))

/-- The support of the pairs of a step lies in every support which contains the sites within `Ma₁` of `Ω₁`. -/
theorem pairSupport_subset {W : Finset (Site S.size)} (hW : ∀ x y, y ∈ D.Ω 1 → Blocks.dinf x y ≤ S.L ^ e * S.L → x ∈ W) :
    D.toSeqDom.pairSupport ⊆ Site.cast D.size_eq_N0 '' (W : Set (Site S.size)) := fun x ⟨v, hv, h⟩ => near_one hW x v hv h

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The hypotheses on a step on a support** (Core, `def:step-setting`): the numbers `M_c = L^{m_c}`, `M_w = L^{m_w}`, `R_W` of the walks, `ε₁` of the
data, and `c_loc` of the background; the Dirichlet domain `Ω_D` of the old sequence; and the support, which contains the sites within `Ma₁` of `Ω₁`. These sites
contain the neighbourhoods of the walk cubes. -/
structure IsStepSupport (hr : G.IsLogRadius r) (hG : G.LieInput) (W : D.Support eM₁ heM₁ R₂) (a₀v a₁v B₃ εBF cloc : ℝ) (V : Data G S) (ε₁ : ℝ)
    (n mc mw RW : ℕ) (ΩD : Set (Tor (ellT S.L S.mT))) : Prop where
  step : IsStepSequence D.toSeqDom n (S.L ^ mc)
  torus : 32 * gridSide D.toSeqDom (S.L ^ e) n ≤ ellT S.L S.mT
  wide : 10 * S.L ^ e < S.L ^ S.mT
  isWide : D.toSeqDom.IsWide ΩD
  cells : ΩD = Set.univ ∨ ∃ K : Set (Tor (ellT S.L S.mT)), K ⊆ Lat (ellT S.L S.mT) (((S.L ^ e : ℕ) : ℝ) * sp S.L S.k 0) ∧
    ΩD = ⋃ c ∈ K, cell (((S.L ^ e : ℕ) : ℝ) * sp S.L S.k 0) c
  support : WalkFamilies.IsWalkSupport D.toSeqDom n mw RW ΩD D.toSeqDom.pairSupport
  near : ∀ x y, y ∈ D.Ω 1 → Blocks.dinf x y ≤ S.L ^ e * S.L → x ∈ W.sites
  one_le_eM₁ : 1 ≤ eM₁
  two_le_R₂ : 2 ≤ R₂
  two_mul_L_le : 2 * S.L ≤ R * S.L ^ e
  minimalOrbit : MinimalOrbit hr D W.sites hG a₀v a₁v B₃
  isRegularData : IsRegularData hr D W.sites V ε₁
  nonneg : 0 ≤ ε₁
  le_a₁v : ε₁ ≤ a₁v
  four_mul_le : 4 * B₃ * ε₁ ≤ a₁v
  one_le_B₃ : 1 ≤ B₃
  B₃_mul_le : B₃ * ε₁ ≤ regAvgSmallConst G r S.L
  a₀v_nonneg : 0 ≤ a₀v
  a₀v_le : a₀v ≤ regAvgSmallConst G r S.L
  le_εBF : ε₁ ≤ εBF
  B₃_mul_le_cloc : B₃ * ε₁ ≤ cloc

/-- `3Ma₀ ≤ Ma₁`. -/
theorem three_collarSide_le (S : SeqDom) : 3 * S.collarSide ≤ ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 1 := by
  have h1 := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ S.L by exact_mod_cast S.three_le_L) S.collarSide_pos.le
  rw [sp_succ]
  unfold SeqDom.collarSide at h1 ⊢
  linarith only [h1]

/-- **The Dirichlet domain and the walks of a step on a support** (Core, "The support of the step"): the conditions on `Ω_D` hold for `collarDomain`, when
`(24 + 2R_W)L·L^{m_w} ≤ M`. -/
theorem collarDomain_conditions {W : Finset (Site S.size)} {n mw RW : ℕ} (hn : n ≤ S.k) (hM : (24 + 2 * RW) * S.L ^ mw * S.L ≤ S.L ^ e)
    (hW : ∀ x y, y ∈ D.Ω 1 → Blocks.dinf x y ≤ S.L ^ e * S.L → x ∈ W) :
    D.toSeqDom.IsWide D.toSeqDom.collarDomain ∧
      WalkFamilies.IsWalkSupport D.toSeqDom n mw RW D.toSeqDom.collarDomain (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) := by
  have h1 : 1 ≤ S.L ^ mw := Nat.one_le_pow _ _ S.L_pos
  have h5 : 5 * S.L ≤ S.L ^ e := (Nat.mul_le_mul_right _ ((by omega : 5 ≤ 24 + 2 * RW).trans (Nat.le_mul_of_pos_right _ h1))).trans hM
  exact ⟨collarDomain_isWide h5, isWalkSupport_collarDomain hn hM fun x v hv h => near_one hW x v hv (h.trans (three_collarSide_le D.toSeqDom))⟩

/-- **The walks of a step read the pair within `Ma₁` of `Ω₁`**, for the Dirichlet domain `collarDomain`. -/
theorem isWalkSupport_pairSupport {n mw RW : ℕ} (hn : n ≤ S.k) (hM : (24 + 2 * RW) * S.L ^ mw * S.L ≤ S.L ^ e) :
    WalkFamilies.IsWalkSupport D.toSeqDom n mw RW D.toSeqDom.collarDomain D.toSeqDom.pairSupport :=
  isWalkSupport_collarDomain hn hM fun _ v hv h => ⟨v, hv, h.trans (three_collarSide_le D.toSeqDom)⟩

variable {hr : G.IsLogRadius r} {hG : G.LieInput} {W : D.Support eM₁ heM₁ R₂} {a₀v a₁v B₃ εBF cloc : ℝ} {V : Data G S} {ε₁ : ℝ} {n : ℕ}
  {ΩD : Set (Tor (ellT S.L S.mT))}

/-- **The setting of a step on a support as a setting of `prop:localised-action`** (Core, `def:step-setting`), with the region `Λ = 𝒪` and the bonds
`𝖻^*(𝒪)`, for a pair setting `Q` with the numbers `ν` and `P₀` and for given data of the old terms. -/
@[simps -fullyApplied S Q ΩD W Wp D OD Λ bs]
def IsStepSupport.toStepGeometry {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm : ℝ}
    (h : W.IsStepSupport hr hG a₀v a₁v B₃ εBF cloc V ε₁ n ν.mc ν.mw ν.RW ΩD) (hL : S.L = R₀.L) (Q : PairSetting hG D.toSeqDom)
    (hQ : Q.HasNumbers P₀ ν κ) (OD : OldTermData D.toSeqDom n) (hNt : IsLeast {m : ℕ | ((S.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt) :
    StepGeometry hG R₀ P₀ ν κ mm a₀v a₁v B₃ εBF cloc S.k n e where
  S := D.toSeqDom
  L_eq := hL
  k_eq := rfl
  mM_eq := rfl
  step := h.step
  torus := h.torus
  wide := h.wide
  Q := Q
  numbers := hQ
  ΩD := ΩD
  isWide := h.isWide
  grid hmw hC hM hR := gridDirichlet_reblock (oldSeq D.toSeqDom n) ν.mw hmw hmw le_rfl hC h.cells hM hR
  W := Site.cast D.size_eq_N0 '' (W.sites : Set (Site S.size))
  Wp := D.toSeqDom.pairSupport
  Wp_sub := pairSupport_subset h.near
  support := h.support
  near_one := fun _ v hv h => ⟨v, hv, h⟩
  D := W.toStepData hr hG h.one_le_eM₁ h.two_le_R₂ h.two_mul_L_le h.minimalOrbit h.isRegularData h.nonneg h.le_a₁v h.four_mul_le h.one_le_B₃
    h.B₃_mul_le h.a₀v_nonneg h.a₀v_le h.le_εBF
  small := h.B₃_mul_le_cloc
  OD := OD
  Nt_least := hNt
  Λ := stepO D.toSeqDom n
  bs := bStarO D.toSeqDom n
  region := Or.inr ⟨rfl, rfl⟩

end DomainSeq.Support

end WilsonLoop

end CoreLean

end
