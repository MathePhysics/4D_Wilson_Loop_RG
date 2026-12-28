module

public import CoreLean.WalkW1First
public import CoreLean.WalkScalarWalks

@[expose] public section

/-! # Frames of the cubes of an admissible walk

At a quadruple admissible for `𝔔_w` on `X(ω)` the configuration is small on `□̃⁹` for every cube `□` of the walk
(radius `0`) with numbers `(α, α₁)`, `α + α₁ < c_w`; it is then small with the numbers `(c_w, c_w)`, the same for all
cubes, and `frame_walk_data` gives a configuration `V` agreeing with it on `□̃⁵` which carries the retained scalar walk
data, with the strength `18L²·27L⁴·2c_w`, and the transports of the blocks. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds
open scoped Matrix.Norms.L2Operator

variable {N : ℕ}

/-- **Smallness is monotone in the numbers.** -/
lemma smallWith_mono_ab {G : GaugeGroup N} {S : SeqDom} {j : ℕ} {Q : Set (Site (SequenceAverages.N0 S))}
    {U0 : Config N (SequenceAverages.N0 S)} {A'' : Form1 N (SequenceAverages.N0 S)} {α α₁ α' α₁' : ℝ}
    (hα : α ≤ α') (hα₁ : α₁ ≤ α₁') (h : RetainedUnit.SmallWith G S j Q U0 A'' α α₁) :
    RetainedUnit.SmallWith G S j Q U0 A'' α' α₁' := by
  obtain ⟨A, v, hv, hA, hA'', hg, hval, hdiff⟩ := h
  refine ⟨A, v, hv, hA, hA'', hg, fun μ x hx hx' => ?_, fun μ μ' ν x h1 h2 h3 h4 h5 => ?_⟩
  · obtain ⟨a, b⟩ := hval μ x hx hx'
    exact ⟨a.trans hα, b.trans hα₁⟩
  · obtain ⟨a, b⟩ := hdiff μ μ' ν x h1 h2 h3 h4 h5
    exact ⟨a.trans hα, b.trans hα₁⟩

lemma smallCfg_mono_ab {G : GaugeGroup N} {S : SeqDom} {j : ℕ} {Q : Set (Site (SequenceAverages.N0 S))}
    {U : Config N (SequenceAverages.N0 S)} {α α₁ α' α₁' : ℝ} (hα : α ≤ α') (hα₁ : α₁ ≤ α₁')
    (h : smallCfg G j Q U α α₁) : smallCfg G j Q U α' α₁' := by
  obtain ⟨U0, B, hU, hs⟩ := h
  exact ⟨U0, B, hU, smallWith_mono_ab hα hα₁ hs⟩

variable [NeZero N]

/-- **A frame for every cube of an admissible walk.** -/
theorem frames_of_admissible (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a : ℝ, 0 < a ∧
      ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), 2 ≤ e → m₀ ≤ m' →
        21 * L ≤ S.L ^ (e - m') → 10 * S.L ^ S.mM < S.L ^ S.mT →
        21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        S.toContSeq.r1 (3 / 8) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))] (cw : ℝ), 0 < cw →
          864 * (S.L : ℝ) ^ 6 * (2 * cw) ≤ 1 → 486 * (S.L : ℝ) ^ 6 * (2 * cw) ≤ a →
        ∀ (RW : ℕ) (ω : RWalk hD RW) (Φ : Quad S N),
          Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) ω.X Φ →
        ∀ c ∈ ω.cubes, c.2 = 0 →
          ∃ V : Config N (SequenceAverages.N0 S),
            (∀ μ x, x ∈ tcube S c.1.1 (cubeC hM hR (q := c.1)) 5 →
              x + unit _ μ ∈ tcube S c.1.1 (cubeC hM hR (q := c.1)) 5 → Φ.U μ x = V μ x) ∧
            RetainedScalarWalkData S hM hR hme heM hD V (18 * (S.L : ℝ) ^ 2 * (0 + 27 * (S.L : ℝ) ^ 4 * (2 * cw))) ∧
            (∀ y : Bp S, VectorBlockTransports S V y 2) ∧
            CubeFrame hM hR hme heM hD Φ.U (18 * (S.L : ℝ) ^ 2 * (0 + 27 * (S.L : ℝ) ^ 4 * (2 * cw))) c.1 := by
  obtain ⟨m₀, hm₀, a, ha, hF⟩ := frame_walk_data (N := N) G hGc hG hconn L hL
  refine ⟨m₀, hm₀, a, ha, ?_⟩
  intro S hSL hM hR e m' hme heM he hm hRe hTor hRM21 hsumRM ΩD hD hW cw hcw h1 h2 RW ω Φ hΦ c hc hc0
  obtain ⟨hcD, -⟩ := ω.mem c hc
  have hX : enl c.1 (0 + 9) ⊆ ω.X := by
    intro x hx
    simp only [RWalk.X, Set.mem_iUnion]
    exact ⟨c, hc, by rw [hc0]; exact hx⟩
  have hQ := hΦ c.1 0 hcD (Nat.zero_le _) hX
  simp only [Qw, if_pos rfl] at hQ
  obtain ⟨α, α₁, hα, hα₁, hlt, hsm⟩ := hQ
  have hsm' : smallCfg G c.1.1 (enl c.1 9) Φ.U cw cw :=
    smallCfg_mono_ab (by linarith) (by linarith) hsm
  obtain ⟨V, hVU, hdat, hVT⟩ := hF S hSL hM hR hme heM he hm hRe hTor hRM21 hsumRM hD c.1
    (inD_of_inDdir S hM hR hD hcD) Φ.U hcw.le hcw.le (by linarith) (by linarith) hsm'
  have hUV : ∀ μ x, x ∈ tcube S c.1.1 (cubeC hM hR (q := c.1)) 5 →
      x + unit _ μ ∈ tcube S c.1.1 (cubeC hM hR (q := c.1)) 5 → Φ.U μ x = V μ x :=
    fun μ x h1 h2 => (hVU μ x h1 h2).symm
  have h2cw : cw + cw = 2 * cw := by ring
  rw [h2cw] at hdat
  refine ⟨V, hUV, hdat, hVT, V, hUV, fun r hr => ?_⟩
  obtain ⟨-, -, F, -⟩ := hdat.cubes r hr
  exact ⟨F⟩

end CoreLean.WalkFamilies
