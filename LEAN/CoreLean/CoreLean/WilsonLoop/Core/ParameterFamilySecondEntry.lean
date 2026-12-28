module

public import CoreLean.LADomGauge
public import CoreLean.LAFieldRepCongr
public import CoreLean.LAJLocal
public import CoreLean.SecondEntry12
public import CoreLean.WilsonLoop.Core.ParameterFamilyFrames

/-!
# The fields with parameters read the second entry of a quadruple, and not its forms

The operators with parameters are formed at a quadruple `(U, K, ψ, p)`, which stands for the pair
`(U, 𝐉)` with `𝐉 = D^*K + Dψ + p`.  By Core `lem:second-entry`(i) the terms of the walk families are
functions of the pair.  This file makes this a property of the families of a sequence of domains and
derives it for the function `𝓗°(s; 𝔟)`.

## Main definitions

* `ParameterFamilies.IsPairFunction`: the terms of the three families read `𝐉` and not `(K, ψ, p)`.
* `ParameterFamilies.SamePairOn`: two quadruples of one pair on a set of sites.

## Main statements

* `ParameterFamilies.IsPairFunction.solution_eq`, `.field_eq`: the functions `𝓗(s; 𝔟)` and
  `𝓗°(s; 𝔟)` are the same at two quadruples of one pair on `Y(σ)`.
* `ParameterFamilies.IsPairFunction.framedField_eq`: `𝓗°` in a frame is the same in two frames of
  one pair whose transition has values in `G`.

## Implementation notes

* **The property is not a field of `ParameterFamilies`**, and not one of
  `LocalisationWalkConstants.IsSupplied`: the results on the fields which do not compare two
  divergence forms do not need it.  The families which are constructed from the walks have it
  (`exists_localisationWalkConstants_suppliesFamiliesWith_isPairFunction`).
* **Which bonds are compared.**  The configurations agree on the bonds of `Y(σ)`, and the second
  entries at its interior bonds, those whose six plaquettes lie in `Y(σ)`.  Upstream's
  `paramField_rep_congr`, on which the proof rests, compares configurations on the whole torus.
  They are first replaced by `1` at the bonds which are not bonds of `Y(σ)`.

## References

* Core `lem:second-entry`(i), `eq:same-second-entry`, `prop:parameter-field`(iv), (vi),
  `def:chain-fields`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices RetainedSmallField SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal
  WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace ParameterFamilies

variable {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}

/-- **The terms of the three families read the second entry of a quadruple, and not its forms**
(Core `lem:second-entry`(i), `eq:same-second-entry`): at two quadruples with one configuration in
`Gᶜ` and antisymmetric `K`, which are admissible on the set `X(ω)` of the walk and have the same
second entry at the interior bonds of `X(ω)`, the terms are the same. -/
structure IsPairFunction (E : ParameterFamilies T hG m n κ) : Prop where
  /-- The block size of the walks is at least `L³`, so that the bonds on which the fields live are
  interior bonds of `Y(σ)`. -/
  three_le : 3 ≤ T.mM
  /-- The terms of `H`. -/
  H : GridMaps.SEProper (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ E.β)
    (VOk G) E.ωH E.KH
  /-- The terms of `H₀`. -/
  H₀ : GridMaps.SEProper (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ E.β)
    (VOk G) E.ω₀ E.K₀
  /-- The terms of `G̃`. -/
  Gt : GridMaps.SEProper (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ E.β)
    (VOk G) E.ωT E.KT

variable {E : ParameterFamilies T hG m n κ} {Yc : Set (Tor (ellT T.L T.mT))}
  {σ : Finset (Tor (ellT T.L T.mT))} {s s' : Tor (ellT T.L T.mT) → ℂ} {Φ Φ' : Quad T N}
  {k k' : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {𝔟 𝔟' : LBond T → Matrix (Fin N) (Fin N) ℂ}

omit [NeZero N] in
/-- **Two quadruples of one pair on a set `Y` of sites** (Core `eq:same-second-entry`): the
configurations agree on the bonds of `Y`, and the second entries `D^*K + Dψ + p` agree at the bonds
whose six plaquettes lie in `Y`. -/
structure SamePairOn (Y : Set (Site (SequenceAverages.N0 T))) (Φ Φ' : Quad T N) : Prop where
  /-- The configurations agree on the bonds of `Y`. -/
  config : ∀ μ x, x ∈ Y → x + unit _ μ ∈ Y → Φ.U μ x = Φ'.U μ x
  /-- The second entries agree at the interior bonds of `Y`. -/
  entry : ∀ μ x, IsInteriorBond T Y μ x → Φ.J μ x = Φ'.J μ x

open Classical in
/-- The quadruple with the configuration `1` at the bonds which are not bonds of `Y`. -/
private def cutConfig (Y : Set (Site (SequenceAverages.N0 T)))
    (U : Config N (SequenceAverages.N0 T)) : Config N (SequenceAverages.N0 T) :=
  fun μ x ↦ if x ∈ Y ∧ x + unit _ μ ∈ Y then U μ x else 1

/-- **The function `𝓗(s; 𝔟)` reads the second entry of the quadruple, and not its forms** (Core
`lem:second-entry`(i), `prop:parameter-field`(iv)). -/
theorem IsPairFunction.solution_eq (hE : E.IsPairFunction) (h : E.IsDefinedAt Yc σ s Φ)
    (h' : E.IsDefinedAt Yc σ s' Φ') (hΦ : SamePairOn (YSigma (S := T) m n Yc σ) Φ Φ')
    (hU : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ →
      Φ.U μ x ∈ G.complexified)
    (hs : ∀ c ∈ σ, s c = s' c) (h𝔟 : E.IsSmallData Yc σ 1 𝔟) (h𝔟' : E.IsSmallData Yc σ 1 𝔟')
    (hbb : ∀ c : LBond T, c.val.2.1 ∈ region T m n Yc σ → 𝔟 c = 𝔟' c) :
    (E.solution Yc σ s Φ 𝔟).val = (E.solution Yc σ s' Φ' 𝔟').val := by
  classical
  set Y := YSigma (S := T) m n Yc σ
  set V := cutConfig Y Φ.U with hV
  have hVU {μ x} (hx : x ∈ Y) (hx' : x + unit _ μ ∈ Y) : V μ x = Φ.U μ x :=
    ite_eq_left ⟨hx, hx'⟩
  have hVG (μ x) : V μ x ∈ G.complexified := by
    rw [hV, cutConfig]
    split_ifs with hx
    exacts [hU μ x hx.1 hx.2, one_mem _]
  have h₁ : Φ.EqOn ⟨V, Φ.K, Φ.ψ, Φ.p⟩ Y :=
    ⟨fun _ _ ↦ rfl, fun _ _ hx hx' ↦ ⟨(hVU hx hx').symm, rfl⟩, fun _ _ _ _ _ _ _ ↦ rfl⟩
  have h₁' : Φ'.EqOn ⟨V, Φ'.K, Φ'.ψ, Φ'.p⟩ Y :=
    ⟨fun _ _ ↦ rfl, fun _ _ hx hx' ↦ ⟨((hVU hx hx').trans (hΦ.config _ _ hx hx')).symm, rfl⟩,
      fun _ _ _ _ _ _ _ ↦ rfl⟩
  have hd : E.IsDefinedAt Yc σ s ⟨V, Φ.K, Φ.ψ, Φ.p⟩ :=
    ⟨h.cells, h.norm_lt, h.lie, h.skew, admissible_QXT_eqOn _ _ _ _ _ _ h.adm h₁.symm⟩
  have hd' : E.IsDefinedAt Yc σ s' ⟨V, Φ'.K, Φ'.ψ, Φ'.p⟩ :=
    ⟨h'.cells, h'.norm_lt, h'.lie, h'.skew, admissible_QXT_eqOn _ _ _ _ _ _ h'.adm h₁'.symm⟩
  have key := paramField_rep_congr hG hE.three_le E.le_top Yc σ hE.H hE.H₀ hE.Gt E.a₃ E.a₅
    (fun c ↦ s' c) (Φ := ⟨V, Φ.K, Φ.ψ, Φ.p⟩) (Φ' := ⟨V, Φ'.K, Φ'.ψ, Φ'.p⟩)
    ⟨hVG, fun _ _ _ ↦ h.skew _ _ _⟩ ⟨hVG, fun _ _ _ ↦ h'.skew _ _ _⟩ rfl (fun _ _ _ _ h ↦ h)
    subset_rfl
    hd.adm hd'.adm (fun μ x hx ↦ ?_) (rowsOf _ 𝔟')
  · rw [solution_congr h hd h₁ (fun _ _ ↦ rfl) h𝔟 h𝔟 fun _ _ ↦ rfl,
      solution_congr h' hd' h₁' (fun _ _ ↦ rfl) h𝔟' h𝔟' fun _ _ ↦ rfl,
      solution_congr hd ⟨hd.cells, hd'.norm_lt, hd.lie, hd.skew, hd.adm⟩
        ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ ↦ rfl⟩ hs h𝔟 h𝔟' hbb]
    exact congrArg Subtype.val key.symm
  · rw [← quadJ_congr_interior (Φ := ⟨V, Φ'.K, Φ'.ψ, Φ'.p⟩) (Φ' := Φ') hx
        (fun _ _ hy hy' ↦ (h₁'.2.1 _ _ hy hy').1) rfl rfl rfl,
      ← quadJ_congr_interior (Φ := ⟨V, Φ.K, Φ.ψ, Φ.p⟩) (Φ' := Φ) hx
        (fun _ _ hy hy' ↦ (h₁.2.1 _ _ hy hy').1) rfl rfl rfl]
    exact (hΦ.entry μ x hx).symm

/-- **The function `𝓗°(s; 𝔟)` reads the second entry of the quadruple, and not its forms** (Core
`lem:second-entry`(i), `prop:parameter-field`(iv)). -/
theorem IsPairFunction.field_eq (hE : E.IsPairFunction) (h : E.IsDefinedAt Yc σ s Φ)
    (h' : E.IsDefinedAt Yc σ s' Φ') (hΦ : SamePairOn (YSigma (S := T) m n Yc σ) Φ Φ')
    (hU : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ →
      Φ.U μ x ∈ G.complexified)
    (hs : ∀ c ∈ σ, s c = s' c) (h𝔟 : E.IsSmallData Yc σ 1 𝔟) (h𝔟' : E.IsSmallData Yc σ 1 𝔟')
    (hbb : ∀ c : LBond T, c.val.2.1 ∈ region T m n Yc σ → 𝔟 c = 𝔟' c) :
    E.field Yc σ s Φ 𝔟 = E.field Yc σ s' Φ' 𝔟' := by
  rw [field, field, hE.solution_eq h h' hΦ hU hs h𝔟 h𝔟' hbb, hE.solution_eq h h' hΦ hU hs
    (h𝔟.zero zero_le_one) (h𝔟'.zero zero_le_one) fun _ _ ↦ rfl]

variable {k k' : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **The function `𝓗°` in a frame reads the second entry of the pair, and not its divergence form
or its frame** (Core `def:chain-fields`, with `lem:second-entry`(i) and
`prop:parameter-field`(iv), (vi)): it is the same in two frames of one pair on `Y(σ)` whose
transition has values in `G` there. -/
theorem IsPairFunction.framedField_eq [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hE : E.IsPairFunction) (h : E.IsDefinedAt Yc σ s Φ) (h' : E.IsDefinedAt Yc σ s' Φ')
    (hΦ : SamePairOn (YSigma (S := T) m n Yc σ) (Φ.gauge k) (Φ'.gauge k'))
    (hk : ∀ x ∈ YSigma (S := T) m n Yc σ, (k' x)⁻¹ * k x ∈ G.carrier)
    (hU : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ →
      Φ'.U μ x ∈ G.complexified)
    (hs : ∀ c ∈ σ, s c = s' c)
    (hbb : ∀ c : LBond T, c.val.2.1 ∈ region T m n Yc σ → 𝔟 c = 𝔟' c)
    (h𝔟 : E.IsSmallData Yc σ 16 (gaugeRow k⁻¹ 𝔟))
    (h𝔟' : E.IsSmallData Yc σ 1 (gaugeRow k'⁻¹ 𝔟')) :
    E.framedField Yc σ s Φ k 𝔟 = E.framedField Yc σ s' Φ' k' 𝔟' := by
  classical
  set Y := YSigma (S := T) m n Yc σ
  -- the quadruple of the first frame, transformed to the second one
  set u : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ :=
    Y.piecewise (fun x ↦ (k' x)⁻¹ * k x) 1 with hu
  have huY {x} (hx : x ∈ Y) : u x = (k' x)⁻¹ * k x := Set.piecewise_eq_of_mem _ _ _ hx
  have huG (x) : u x ∈ G.carrier := by
    by_cases hx : x ∈ Y
    · exact huY hx ▸ hk x hx
    · rw [hu, Set.piecewise_eq_of_notMem _ _ _ hx]
      exact one_mem _
  have huk {x} (hx : x ∈ Y) (Z : Mat) : Ad (k' x) (Ad (u x) Z) = Ad (k x) Z := by
    rw [huY hx, ← Ad_mul, mul_inv_cancel_left]
  have hle := G.carrier_le_complexified
  have hΨ : E.IsDefinedAt Yc σ s (Φ.gauge u) :=
    h.gauge (fun x ↦ hle (huG x)) (admissible_QXT_gauge hG hle huG h.adm)
  have hconf {μ x} (hx : x ∈ Y) (hx' : x + unit _ μ ∈ Y) : (Φ.gauge u).U μ x = Φ'.U μ x := by
    have hc : k x * Φ.U μ x * (k (x + unit _ μ))⁻¹ = k' x * Φ'.U μ x * (k' (x + unit _ μ))⁻¹ :=
      hΦ.config μ x hx hx'
    change u x * Φ.U μ x * (u (x + unit _ μ))⁻¹ = _
    rw [huY hx, huY hx']
    calc (k' x)⁻¹ * k x * Φ.U μ x * ((k' (x + unit _ μ))⁻¹ * k (x + unit _ μ))⁻¹
        = (k' x)⁻¹ * (k x * Φ.U μ x * (k (x + unit _ μ))⁻¹) * k' (x + unit _ μ) := by group
      _ = Φ'.U μ x := by rw [hc]; group
  have hF : AreFramesOn G Y Φ k (Φ.gauge u) k' := by
    refine ⟨⟨fun x hx ↦ (huk hx _).symm, fun μ x hx hx' ↦ ⟨?_, (huk hx _).symm⟩,
      fun μ ν x hx _ _ _ ↦ (huk hx _).symm⟩, fun x hx ↦ hle (hk x hx), fun x hx Z ↦ ?_⟩
    · refine (hΦ.config μ x hx hx').trans ?_
      change k' x * Φ'.U μ x * _ = k' x * (Φ.gauge u).U μ x * _
      rw [hconf hx hx']
    · linarith [RetainedUnit.norm_Ad_G_le (hk x hx) Z, norm_nonneg Z]
  rw [ParameterFamilies.framedField_eq h hΨ hF (fun _ _ ↦ rfl) hbb h𝔟 h𝔟',
    framedField, framedField]
  refine congrArg (AdF1 k') (hE.field_eq hΨ h' ⟨fun _ _ ↦ hconf, fun μ x hx ↦ ?_⟩
    (fun μ x hx hx' ↦ hconf hx hx' ▸ hU μ x hx hx') hs h𝔟' h𝔟' fun _ _ ↦ rfl)
  have hJ := hΦ.entry μ x hx
  rw [J_gauge, J_gauge] at hJ
  rw [J_gauge]
  change Ad (u x) (Φ.J μ x) = _
  rw [huY hx.1.1, Ad_mul]
  exact (congrArg _ hJ).trans (Ad_inv_Ad _ _)

end ParameterFamilies

end CoreLean.WilsonLoop
