module

public import CoreLean.SS6e
public import CoreLean.P3B15
public import CoreLean.P3B16

@[expose] public section

/-! # `prop:space-stability`(ii), SS6f: the base `U₀` of a chart on `Z^{∼−1}`

Proof of (ii), "The crude bound on the disc": "By Theorem `thm:minimiser`(i) on the support `Z`, `U₀ ∈ 𝔘(B₃ε₁)`, so
that `|U₀(∂p) − id| ≤ B₃ε₁(a₀/a')²` and `a'³‖J(U₀)(b)‖ ≤ B₃ε₁`." For a chart of the minimal sequence of `Z` of the
order `m` whose data have an orbit with the constant `B₃ε₁`, the base `U₀` is critical and regular with `B₃ε₁`
(`regular_of_critical`); the corners of a plaquette of `Z^{∼−1}` (the operation of `π_{m−1}`) and the ends of a bond of
`Z^{∼−1}` are at a distance of at least `Ma_{m−1}` from `Zᶜ` (`tildeNeg_far`), hence in `Ω_m(Z)` (`minimalDomain_deep`,
`minDepth_bound`), and the six plaquettes of such a bond lie in `Z` (`neighbour_mem_of_tildeNeg`). So
`|U₀(∂p) − id| ≤ B₃ε₁(a₀/a_m)²` and `a_m³‖J(U₀)(b)‖ ≤ B₃ε₁` there (`union_U0_bounds`; P3B15, P3B16 for the minimal
sequence of `Z`, with the unit `a_m` of SS6e).
* `union_corner_mem`, `union_U0_bounds`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  SupportCont

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- A site of `Z^{∼−1}` lies in `Z` and in the domain `m` of the minimal sequence of `Z`. -/
theorem union_corner_mem {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ S.k)
    {Z : Set (Tor (ellT S.L S.mT))} {y : Site (SequenceAverages.N0 S)}
    (hy : S.ef y ∈ tildeNeg S (gridSide S (S.L ^ S.mM) (m - 1)) 1 Z) :
    S.ef y ∈ Z ∧ y ∈ (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).toDomSeq.Ω m := by
  have hsM := gridSide_pos S S.mM (m - 1)
  have hM0 : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + (m - 1))) := by have := S.Lpos; positivity
  have hp := ellT_eq_gridSide S (m := S.mM) (j := m - 1) (by have := S.mM_le; omega)
  refine ⟨tildeNeg_subset S hsM hM0 hp Z hy, ?_⟩
  have hb := minDepth_bound S (m₁ := Q.P.m₁) (mc := Q.mc) (mM := S.mM) (n := m - 1) Q.m₁_le hM (i := m) hm1
    (by omega)
  have hg := gridSide_pos S Q.mc m
  have hdeep := minimalDomain_deep S Q.P.m₁ Q.mc Z m hm1 (S.ef y) fun w hw => by
    have := tildeNeg_far S hsM hM0 hp hy hw
    linarith only [this, hb, hg]
  have hΩ : (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).Ω m = minimalDomain S Q.P.m₁ Q.mc Z m :=
    minimalSeq_Ω hmk Q.mc_le le_rfl
  show S.ef y ∈ (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).Ω m
  rw [hΩ]; exact hdeep

/-- **The plaquettes and the current of the base `U₀` on `Z^{∼−1}`.** -/
theorem union_U0_bounds (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) {hG : G.LieInput}
    (S : SeqDom) (Q : PairSetting hG S) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) {m : ℕ} (hm1 : 1 ≤ m)
    (hmk : m ≤ S.k) {Z : Set (Tor (ellT S.L S.mT))}
    {U V : SupportedConfig (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
      (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) N}
    (d : SupportChart hG (derivedSeq S hG Q.P Q.mc m hmk Q.mc_le Z) Q.P Q.m₁_le Z U V) {ε₁ : ℝ}
    (hOrbit : RetainedSupportedMinimalOrbitAt hG (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
      (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z)
      (supportData hG (derivedSeq S hG Q.P Q.mc m hmk Q.mc_le Z) Q.P Q.m₁_le Z U) Q.P.aV0 (Q.P.B₃ * ε₁)) :
    (∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' tildeNeg S (gridSide S (S.L ^ S.mM) (m - 1)) 1 Z) μ ν x →
      hs ((plaq (supportedConfigValue (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) d.U₀) μ ν x : Mat) - 1) ≤
        Q.P.B₃ * ε₁ * (a0 S / sp S.L S.k m) ^ 2) ∧
    (∀ μ x, x ∈ bondsOf (S.ef ⁻¹' tildeNeg S (gridSide S (S.L ^ S.mM) (m - 1)) 1 Z) μ →
      sp S.L S.k m ^ 3 * ‖current (aC S) hG (supportedConfigValue (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le
        Q.m₁_le Z) (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) d.U₀) μ x‖ ≤
        Q.P.B₃ * ε₁) := by
  have hcrit : SupportedCriticalField (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) hG
      (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) d.U₀ := by
    obtain ⟨-, -, -, -, hc⟩ := hOrbit
    exact hc d.U₀ d.minimal
  have hreg := hOrbit.regular_of_critical (AverageHolo.carrier_le_complexified G hGc hconn) d.U₀ d.minimal.1
    d.minimal.2.1 hcrit
  have hcorner : ∀ y : Site (SequenceAverages.N0 S),
      S.ef y ∈ tildeNeg S (gridSide S (S.L ^ S.mM) (m - 1)) 1 Z →
      y ∈ SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z ∩
        (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).toDomSeq.Ω m := fun y hy =>
    union_corner_mem S Q hM hm1 hmk hy
  have hk : m ≤ (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).k := hmk
  refine ⟨fun μ ν x hμν hx => ?_, fun μ x hx => ?_⟩
  · exact (hreg.2 m hk).1 μ ν x ⟨hcorner _ hx.1, hcorner _ hx.2.1, hcorner _ hx.2.2.1, hcorner _ hx.2.2.2⟩
  · have hmM : 1 ≤ S.mM := by
      by_contra h0
      have h00 : S.mM = 0 := by omega
      rw [h00, pow_zero] at hM
      have : 0 < S.L ^ Q.mc := pow_pos S.Lpos _
      nlinarith
    have hnear (z y : Site (SequenceAverages.N0 S)) (hy : y ∈ S.ef ⁻¹' tildeNeg S (gridSide S (S.L ^ S.mM) (m - 1)) 1 Z)
        (hd : dist (S.ef z) (S.ef y) ≤ a0 S) : S.ef z ∈ Z := neighbour_mem_of_tildeNeg S (by omega) hmM hy hd
    have hnb (y : Site (SequenceAverages.N0 S)) (ν : Fin 4) : dist (S.ef (y + unit _ ν)) (S.ef y) ≤ a0 S :=
      support_neighbor_dist S y ν
    have hnb' (y : Site (SequenceAverages.N0 S)) (ν : Fin 4) : dist (S.ef (y - unit _ ν)) (S.ef y) ≤ a0 S := by
      have h := support_neighbor_dist S (y - unit _ ν) ν
      rw [sub_add_cancel, dist_comm] at h
      exact h
    have hxZ : S.ef x ∈ Z := (hcorner x hx.1).1
    have hx1Z : S.ef (x + unit _ μ) ∈ Z := (hcorner _ hx.2).1
    have hSix : Six (PlaqIn (S.ef ⁻¹' Z)) μ x := by
      intro ν hν
      refine ⟨⟨hxZ, hnear _ x hx.1 (hnb x ν), hx1Z, ?_⟩, ⟨hnear _ x hx.1 (hnb' x ν), ?_, ?_, ?_⟩⟩
      · show S.ef (x + unit _ ν + unit _ μ) ∈ Z
        rw [add_right_comm]; exact hnear _ _ hx.2 (hnb _ ν)
      · show S.ef (x - unit _ ν + unit _ ν) ∈ Z
        rw [sub_add_cancel]; exact hxZ
      · have e : x - unit _ ν + unit _ μ = x + unit _ μ - unit _ ν := by abel
        show S.ef (x - unit _ ν + unit _ μ) ∈ Z
        rw [e]; exact hnear _ _ hx.2 (hnb' _ ν)
      · show S.ef (x - unit _ ν + unit _ ν + unit _ μ) ∈ Z
        rw [sub_add_cancel]; exact hx1Z
    have hb := (hreg.2 m hk).2 μ x (hcorner x hx.1) (hcorner _ hx.2) hSix
    have hsp := Lattices.sp_pos (k := S.k) S.Lpos m
    have hsp3 : 0 < sp S.L S.k m ^ 3 := by positivity
    have hb' : ‖current (aC S) hG (supportedConfigValue (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) d.U₀) μ x‖ ≤
        Q.P.B₃ * ε₁ / sp S.L S.k m ^ 3 := hb
    have := mul_le_mul_of_nonneg_left hb' hsp3.le
    rwa [mul_div_cancel₀ _ hsp3.ne'] at this

end RetainedSmallField
end CoreLean

end
