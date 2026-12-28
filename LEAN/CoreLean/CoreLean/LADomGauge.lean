module

public import CoreLean.GridSupT
public import CoreLean.WilsonLoop.Core.Pairs
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Measure.Tilted

@[expose] public section

/-! # The local domains of the second entry are invariant under gauge transformations with values in `G`

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the invariance: the transformed quadruple of a representative
must be admissible for the local domains `𝔔_ΓX` of `lem:unit-second-entry`. Every condition of these domains is
invariant under a gauge transformation `k` with values in `G`: "small on `Q`" (`smallCfg`) because `𝐔 = e^{ia₀B}U₀` on
`Q` gives `𝐔^k = e^{ia₀Ad_kB}U₀^k` (`moveC_gauge`), and `U₀^k` is gauge-fixed by `vk⁻¹` to the same `e^{iA}`
(`gauge_gauge`), while `Ad_k` is an isometry which commutes with the covariant differences (`smallWith_gauge`); the
suprema of the second entry are unchanged (`supIn_Ad`), and so are its Hölder quotients along paths, the transport
`𝐔^k(γ) = k(x)𝐔(γ)k(x')⁻¹` along a path from `x` to `x'` (`hol_gauge`) conjugating the difference by `k(x)`
(`holdIn_gauge`). So the domains (`mem_QGamXT_gauge`) and admissibility (`admissible_QGamXT_gauge`) are invariant.
* `smallWith_gauge`, `smallCfg_gauge`, `QSmall_gauge`, `supIn_Ad`, `holdIn_gauge`, `vxSize_gauge`, `mem_QGamXT_gauge`,
  `admissible_QGamXT_gauge`, `mem_QXT_gauge`, `admissible_QXT_gauge`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity Transports

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] in
/-- **A path is a chain, with the same end point.** -/
theorem isPath_chain {n : ℕ} : ∀ (γ : List (Bond n)) (x : Site n), IsPath x γ →
    LatticePaths.Chain x γ ∧ pend x γ = LatticePaths.endpt x γ
  | [], x, _ => ⟨trivial, rfl⟩
  | b :: γ, x, ⟨hb, hγ⟩ => by
    obtain ⟨h1, h2⟩ := isPath_chain γ b.plus hγ
    exact ⟨⟨hb, h1⟩, h2⟩

omit [NeZero N] in
/-- **"Small with `α`, `α₁`" is invariant under gauge transformations with values in `G`.** -/
theorem smallWith_gauge (hG : G.LieInput) (hle : G.carrier ≤ G.complexified) {S : SeqDom} {j : ℕ} {Q : Set (Site (SequenceAverages.N0 S))}
    {U0 : Config N (SequenceAverages.N0 S)} {A'' : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ}
    {k : Site (SequenceAverages.N0 S) → GLN} (hk : ∀ x, k x ∈ G.carrier)
    (h : RetainedUnit.SmallWith G S j Q U0 A'' α α₁) :
    RetainedUnit.SmallWith G S j Q (U0.gauge k) (RelativeAverage.AdF k A'') α α₁ := by
  obtain ⟨A, v, hv, hA, hA'', hgf, hb, hgrad⟩ := h
  refine ⟨A, fun x => v x * (k x)⁻¹, fun x => G.carrier.mul_mem (hv x) (G.carrier.inv_mem (hk x)), hA,
    fun μ x => GaugeGroup.Ad_mem_lieC hG (hle (hk x)) (hA'' μ x), fun μ x hx hx' => ?_, fun μ x hx hx' => ?_,
    fun μ μ' ν x h1 h2 h3 h4 h5 => ?_⟩
  · rw [RetainedSmallField.gauge_gauge]
    have e : (fun x => v x * (k x)⁻¹ * k x) = v := funext fun x => by group
    rw [e]
    exact hgf μ x hx hx'
  · have e : ‖RelativeAverage.AdF k A'' μ x‖ = ‖A'' μ x‖ := SmallPlaquettes.norm_Ad_unitary G (hk x) _
    rw [e]
    exact hb μ x hx hx'
  · obtain ⟨g1, g2⟩ := hgrad μ μ' ν x h1 h2 h3 h4 h5
    refine ⟨g1, ?_⟩
    have e1 : ‖RelativeAverage.AdF k A'' μ x‖ = ‖A'' μ x‖ := SmallPlaquettes.norm_Ad_unitary G (hk x) _
    have e2 : Ad ((U0.gauge k) μ' x) (RelativeAverage.AdF k A'' ν (x + unit _ μ')) - RelativeAverage.AdF k A'' ν x =
        Ad (k x) (Ad (U0 μ' x) (A'' ν (x + unit _ μ')) - A'' ν x) := by
      show Ad (k x * U0 μ' x * (k (x + unit _ μ'))⁻¹) (Ad (k (x + unit _ μ')) (A'' ν (x + unit _ μ'))) -
        Ad (k x) (A'' ν x) = _
      rw [Ad_mul, Ad_mul, ← Ad_mul ((k (x + unit _ μ'))⁻¹), inv_mul_cancel, Ad_one, Ad_sub]
    have e3 : ‖Ad (k x) (Ad (U0 μ' x) (A'' ν (x + unit _ μ')) - A'' ν x)‖ =
        ‖Ad (U0 μ' x) (A'' ν (x + unit _ μ')) - A'' ν x‖ := SmallPlaquettes.norm_Ad_unitary G (hk x) _
    rw [e1, e2, e3]
    exact g2

omit [NeZero N] in
/-- **"Small on `Q`" is invariant under gauge transformations with values in `G`.** -/
theorem smallCfg_gauge (hG : G.LieInput) (hle : G.carrier ≤ G.complexified) {S : SeqDom} {j : ℕ} {Q : Set (Site (SequenceAverages.N0 S))}
    {U : Config N (SequenceAverages.N0 S)} {α α₁ : ℝ} {k : Site (SequenceAverages.N0 S) → GLN}
    (hk : ∀ x, k x ∈ G.carrier) (h : smallCfg G j Q U α α₁) : smallCfg G j Q (U.gauge k) α α₁ := by
  obtain ⟨U0, B, hU, hsw⟩ := h
  refine ⟨U0.gauge k, RelativeAverage.AdF k B, fun μ x hx hx' => ?_, smallWith_gauge hG hle hk hsw⟩
  rw [RelativeAverage.moveC_gauge]
  show k x * U μ x * (k (x + unit _ μ))⁻¹ = k x * AverageHolo.moveC U0 B μ x * (k (x + unit _ μ))⁻¹
  rw [hU μ x hx hx']

omit [NeZero N] in
/-- **The domains "small on `□̃^m`" are invariant under gauge transformations with values in `G`.** -/
theorem QSmall_gauge (hG : G.LieInput) (hle : G.carrier ≤ G.complexified) {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {c : ℝ} {m : ℕ} {q : Cube S hM hR} {Φ : Quad S N} {k : Site (SequenceAverages.N0 S) → GLN}
    (hk : ∀ x, k x ∈ G.carrier) (h : Φ ∈ QSmall G c m q) : Φ.gauge k ∈ QSmall G c m q := by
  obtain ⟨α, α₁, h0, h1, hc, hs⟩ := h
  exact ⟨α, α₁, h0, h1, hc, smallCfg_gauge hG hle hk hs⟩

omit [NeZero N] in
/-- **The suprema of a family are unchanged by `Ad_k`** for `k` with values in `G`. -/
theorem supIn_Ad {S : SeqDom} {ι : Type*} (f : ι → Site (SequenceAverages.N0 S) → Mat)
    (P : ι → Site (SequenceAverages.N0 S) → Prop) {k : Site (SequenceAverages.N0 S) → GLN}
    (hk : ∀ x, k x ∈ G.carrier) : supIn (fun i x => Ad (k x) (f i x)) P = supIn f P := by
  have e : (fun a : ι × Site (SequenceAverages.N0 S) => ‖Ad (k a.2) (f a.1 a.2)‖) = fun a => ‖f a.1 a.2‖ :=
    funext fun a => SmallPlaquettes.norm_Ad_unitary G (hk a.2) _
  show sSup ((fun a : ι × Site (SequenceAverages.N0 S) => ‖Ad (k a.2) (f a.1 a.2)‖) '' {a | P a.1 a.2}) =
    sSup ((fun a : ι × Site (SequenceAverages.N0 S) => ‖f a.1 a.2‖) '' {a | P a.1 a.2})
  rw [e]

omit [NeZero N] in
/-- **The Hölder quotients along paths are unchanged by a gauge transformation with values in `G`.** -/
theorem holdIn_gauge {S : SeqDom} {ι : Type*} (j : ℕ) (U : Config N (SequenceAverages.N0 S)) (β : ℝ)
    (f : ι → Site (SequenceAverages.N0 S) → Mat) (P : ι → Site (SequenceAverages.N0 S) → Prop)
    (X : Set (Site (SequenceAverages.N0 S))) {k : Site (SequenceAverages.N0 S) → GLN} (hk : ∀ x, k x ∈ G.carrier) :
    holdIn j (U.gauge k) β (fun i x => Ad (k x) (f i x)) P X = holdIn j U β f P X := by
  have h : ∀ a ∈ holdIdx j P X, holdTerm j (U.gauge k) β (fun i x => Ad (k x) (f i x)) a = holdTerm j U β f a := by
    intro a ha
    obtain ⟨-, -, -, -, ⟨hpath, hend, -⟩, -⟩ := ha
    obtain ⟨hch, hpe⟩ := isPath_chain a.2.2.2 a.2.1 hpath
    have hhol := RegularAverages.hol_gauge U k a.2.2.2 a.2.1 hch
    rw [← hpe, hend] at hhol
    unfold holdTerm
    have e : Ad ((U.gauge k).hol a.2.2.2) (Ad (k a.2.2.1) (f a.1 a.2.2.1)) - Ad (k a.2.1) (f a.1 a.2.1) =
        Ad (k a.2.1) (Ad (U.hol a.2.2.2) (f a.1 a.2.2.1) - f a.1 a.2.1) := by
      rw [hhol, Ad_mul, Ad_mul, ← Ad_mul ((k a.2.2.1)⁻¹), inv_mul_cancel, Ad_one, Ad_sub]
    show _ * ‖Ad ((U.gauge k).hol a.2.2.2) (Ad (k a.2.2.1) (f a.1 a.2.2.1)) - Ad (k a.2.1) (f a.1 a.2.1)‖ = _
    rw [e, SmallPlaquettes.norm_Ad_unitary G (hk _)]
  unfold holdIn
  rw [Set.image_congr h]

omit [NeZero N] in
/-- **The size of the second entry is unchanged by a gauge transformation with values in `G`.** -/
theorem vxSize_gauge {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} (q : Cube S hM hR) (β : ℝ)
    (Φ : Quad S N) {k : Site (SequenceAverages.N0 S) → GLN} (hk : ∀ x, k x ∈ G.carrier) :
    vxSize q β (Φ.gauge k) = vxSize q β Φ := by
  unfold vxSize
  have hK := supIn_Ad (fun i : Fin 4 × Fin 4 => Φ.K i.1 i.2) (plaqIn (enl q 9)) hk
  have hK' := holdIn_gauge q.1 Φ.U β (fun i : Fin 4 × Fin 4 => Φ.K i.1 i.2) (plaqIn (enl q 9)) (enl q 9) hk
  have hψ := supIn_Ad (fun _ : Unit => Φ.ψ) (siteIn (enl q 9)) hk
  have hψ' := holdIn_gauge q.1 Φ.U β (fun _ : Unit => Φ.ψ) (siteIn (enl q 9)) (enl q 9) hk
  have hp := supIn_Ad Φ.p (bondIn (enl q 9)) hk
  simp only [Quad.gauge] at *
  rw [hK, hK', hψ, hψ']
  have hp' : supIn (RelativeAverage.AdF k Φ.p) (bondIn (enl q 9)) = supIn Φ.p (bondIn (enl q 9)) := hp
  rw [hp']

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

omit [NeZero N] in
/-- **The domains `𝔔_ΓX` are invariant under gauge transformations with values in `G`.** -/
theorem mem_QGamXT_gauge (hG : G.LieInput) (hle : G.carrier ≤ G.complexified) {ccube cE : ℝ} {RX : ℕ} {cGam : ℝ} {RW n : ℕ}
    {cGam' γ β : ℝ} {q : Cube S hM hR} {r : ℕ} {Φ : Quad S N} {k : Site (SequenceAverages.N0 S) → GLN}
    (hk : ∀ x, k x ∈ G.carrier) (h : Φ ∈ QGamXT (hM := hM) (hR := hR) G ccube cE RX cGam RW n cGam' γ β q r) :
    Φ.gauge k ∈ QGamXT (hM := hM) (hR := hR) G ccube cE RX cGam RW n cGam' γ β q r := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · unfold QGam' QGam QY at h1 ⊢
    split_ifs at h1 ⊢ <;>
      first
      | exact QSmall_gauge hG hle hk h1
      | exact ⟨⟨QSmall_gauge hG hle hk h1.1.1, QSmall_gauge hG hle hk h1.1.2⟩, QSmall_gauge hG hle hk h1.2⟩
      | exact ⟨QSmall_gauge hG hle hk h1.1, QSmall_gauge hG hle hk h1.2⟩
      | exact ⟨Set.mem_univ _, QSmall_gauge hG hle hk h1.2⟩
      | exact Set.mem_univ _
  · unfold QvT at h2 ⊢
    split_ifs at h2 ⊢
    · exact ⟨QSmall_gauge hG hle hk h2.1, by rw [vxSize_gauge q β Φ hk]; exact h2.2⟩
    · exact Set.mem_univ _

omit [NeZero N] in
/-- **Admissibility for `𝔔_ΓX` is invariant under gauge transformations with values in `G`.** -/
theorem admissible_QGamXT_gauge (hG : G.LieInput) (hle : G.carrier ≤ G.complexified)
    {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW' : ℕ} {ccube cE : ℝ} {RX : ℕ} {cGam : ℝ}
    {RW n : ℕ} {cGam' γ β : ℝ} {Y : Set (Site (SequenceAverages.N0 S))} {Φ : Quad S N}
    {k : Site (SequenceAverages.N0 S) → GLN} (hk : ∀ x, k x ∈ G.carrier)
    (h : Admissible hD RW' (QGamXT (hM := hM) (hR := hR) G ccube cE RX cGam RW n cGam' γ β) Y Φ) :
    Admissible hD RW' (QGamXT (hM := hM) (hR := hR) G ccube cE RX cGam RW n cGam' γ β) Y (Φ.gauge k) :=
  fun q r hq hr hqY => mem_QGamXT_gauge hG hle hk (h q r hq hr hqY)

omit [NeZero N] in
/-- **The domains `𝔔_X` are invariant under gauge transformations with values in `G`.** -/
theorem mem_QXT_gauge (hG : G.LieInput) (hle : G.carrier ≤ G.complexified) {ccube cE : ℝ} {RX : ℕ} {γ β : ℝ}
    {q : Cube S hM hR} {r : ℕ} {Φ : Quad S N} {k : Site (SequenceAverages.N0 S) → GLN}
    (hk : ∀ x, k x ∈ G.carrier) (h : Φ ∈ QXT (hM := hM) (hR := hR) G ccube cE RX γ β q r) :
    Φ.gauge k ∈ QXT (hM := hM) (hR := hR) G ccube cE RX γ β q r := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · unfold QY at h1 ⊢
    split_ifs at h1 ⊢ <;>
      first
      | exact QSmall_gauge hG hle hk h1
      | exact ⟨QSmall_gauge hG hle hk h1.1, QSmall_gauge hG hle hk h1.2⟩
      | exact Set.mem_univ _
  · unfold QvT at h2 ⊢
    split_ifs at h2 ⊢
    · exact ⟨QSmall_gauge hG hle hk h2.1, by rw [vxSize_gauge q β Φ hk]; exact h2.2⟩
    · exact Set.mem_univ _

omit [NeZero N] in
/-- **Admissibility for `𝔔_X` is invariant under gauge transformations with values in `G`.** -/
theorem admissible_QXT_gauge (hG : G.LieInput) (hle : G.carrier ≤ G.complexified)
    {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW' : ℕ} {ccube cE : ℝ} {RX : ℕ} {γ β : ℝ}
    {Y : Set (Site (SequenceAverages.N0 S))} {Φ : Quad S N} {k : Site (SequenceAverages.N0 S) → GLN}
    (hk : ∀ x, k x ∈ G.carrier) (h : Admissible hD RW' (QXT (hM := hM) (hR := hR) G ccube cE RX γ β) Y Φ) :
    Admissible hD RW' (QXT (hM := hM) (hR := hR) G ccube cE RX γ β) Y (Φ.gauge k) :=
  fun q r hq hr hqY => mem_QXT_gauge hG hle hk (h q r hq hr hqY)

end WalkFamilies
end CoreLean
