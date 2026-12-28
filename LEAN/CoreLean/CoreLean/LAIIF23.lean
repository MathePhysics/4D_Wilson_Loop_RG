module

public import CoreLean.LASpaceTransport
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

/-! # Paths in the image of a region, and the holonomy bounds at the transported data

BALABAN_CORE.tex, `lem:layer-pair`(i) and `lem:domain-pair-admissible` at the transported critical data: the bound
`‖Ad_{𝐔^Y(γ)}Z‖ ⩽ 2‖Z‖` along the paths of length at most `L^n` whose bonds lie in `Y^{∼−1}` (the hypothesis `hAdY` of the
comparison of the fourth terms). A path of the second setting whose bonds have their ends in `τ(W)`, `W ⊆ X̂`, is the image
of a path whose bonds have their ends in `W`: each end has a preimage, and the next end is a unit step from it, so its
preimage is the unit step from the preimage (`GridMap.ofs_mem_image_iff`, `GridMap.map_ofs`) (`path_pullback`). The
holonomies agree when the configurations agree at the corresponding bonds of `W`, so the bounds are carried
(`hol_bound_push`); with `W = Y^{∼−1}` and `τ(Y^{∼−1}) = τ(Y)^{∼−1}` (`tildeNeg_fine_map`) this is `hAdY` in the second
setting. No condition of length against distance enters: the hypothesis is on the bonds of the path.
* `unit_step_pre`, `path_pullback`, `hol_bound_push`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages SequenceOperators LatticePaths

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WGrid

variable {G : WGrid}

omit [NeZero N] in
/-- **A unit step in the image of `W` is the image of a unit step in `W`.** -/
lemma unit_step_pre {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X) {x : Site (SequenceAverages.N0 G.T)}
    (hx : x ∈ W) (μ : Fin 4) (c : ℤ) (hc : |c| ≤ 1)
    (h : ofs (G.τ.map x) (Pi.single (G.τ.σ μ) c) ∈ G.τ.map '' W) :
    ofs x (Pi.single μ c) ∈ W ∧ G.τ.map (ofs x (Pi.single μ c)) = ofs (G.τ.map x) (Pi.single (G.τ.σ μ) c) := by
  have h2 := G.two_lt_N0
  have hs : ∀ i, |(Pi.single μ c : Fin 4 → ℤ) i| ≤ 1 := fun i => by
    by_cases hi : i = μ
    · subst hi; simpa using hc
    · simp [Pi.single_apply, hi]
  have hw : ∀ i, 2 * |(Pi.single μ c : Fin 4 → ℤ) i| < (SequenceAverages.N0 G.T : ℤ) := fun i => by
    have := hs i; have := h2.1; omega
  have hw' : ∀ i, 2 * |(Pi.single μ c : Fin 4 → ℤ) i| < (SequenceAverages.N0 G.T' : ℤ) := fun i => by
    have := hs i; have := h2.2; omega
  have hs1 := single_comp_symm G.τ.σ μ c
  have hm := (G.τ.ofs_mem_image_iff hW (hW hx) hw hw').1 (by rw [hs1]; exact h)
  exact ⟨hm, (G.τ.map_ofs (hW hx) (hW hm) hw hw').trans (congrArg (ofs _) hs1)⟩

omit [NeZero N] in
/-- **A path of the second setting with its bonds in `τ(W)` is the image of a path with its bonds in `W`**, with the
same holonomy when the configurations agree at the corresponding bonds of `W`. -/
theorem path_pullback {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)
    (C : Config N (SequenceAverages.N0 G.T)) (Ct : Config N (SequenceAverages.N0 G.T'))
    (hC : ∀ μ x, x ∈ W → x + unit _ μ ∈ W → Ct (G.τ.σ μ) (G.τ.map x) = C μ x) :
    ∀ γ' : List (Bond (SequenceAverages.N0 G.T')), (∀ b ∈ γ', b.site ∈ G.τ.map '' W ∧ b.plus ∈ G.τ.map '' W) →
      ∃ γ : List (Bond (SequenceAverages.N0 G.T)), γ.length = γ'.length ∧ (∀ b ∈ γ, b.site ∈ W ∧ b.plus ∈ W) ∧
        Ct.hol γ' = C.hol γ := by
  intro γ'
  induction γ' with
  | nil => intro _; exact ⟨[], rfl, fun b hb => absurd hb (List.not_mem_nil), rfl⟩
  | cons b' rest ih =>
    intro hγ
    obtain ⟨γ, hlen, hγW, hhol⟩ := ih fun b hb => hγ b (List.mem_cons_of_mem _ hb)
    obtain ⟨⟨x, hxW, hxe⟩, hplus⟩ := hγ b' List.mem_cons_self
    obtain ⟨xs, xd, xp⟩ := b'
    obtain ⟨xd, rfl⟩ := G.τ.σ.surjective xd
    simp only at hxe
    subst hxe
    -- the other end
    have key : ∃ b : Bond (SequenceAverages.N0 G.T), b.site = x ∧ b.dir = xd ∧ b.pos = xp ∧ b.plus ∈ W ∧
        Ct.val ⟨G.τ.map x, G.τ.σ xd, xp⟩ = C.val b := by
      cases xp with
      | true =>
        have hp : ofs (G.τ.map x) (Pi.single (G.τ.σ xd) 1) ∈ G.τ.map '' W := by
          have := hplus; simp only [Bond.plus, if_true] at this
          rwa [add_unit_eq_ofs] at this
        obtain ⟨hm, hme⟩ := unit_step_pre hW hxW xd 1 (by norm_num) hp
        refine ⟨⟨x, xd, true⟩, rfl, rfl, rfl, ?_, ?_⟩
        · show (if true then x + unit _ xd else x - unit _ xd) ∈ W
          simp only [if_true]; rw [add_unit_eq_ofs]; exact hm
        · simp only [Config.val, if_true]
          exact hC xd x hxW (by rw [add_unit_eq_ofs]; exact hm)
      | false =>
        have hp : ofs (G.τ.map x) (Pi.single (G.τ.σ xd) (-1)) ∈ G.τ.map '' W := by
          have := hplus; simp only [Bond.plus] at this
          rwa [if_neg (by decide), sub_unit_eq_ofs] at this
        obtain ⟨hm, hme⟩ := unit_step_pre hW hxW xd (-1) (by norm_num) hp
        refine ⟨⟨x, xd, false⟩, rfl, rfl, rfl, ?_, ?_⟩
        · show (if false then x + unit _ xd else x - unit _ xd) ∈ W
          rw [if_neg (by decide), sub_unit_eq_ofs]; exact hm
        · simp only [Config.val, if_neg (show ¬ (false = true) by decide)]
          rw [sub_unit_eq_ofs, sub_unit_eq_ofs, ← hme]
          have e1 : ofs x (Pi.single xd (-1)) + unit _ xd = x := by
            rw [← sub_unit_eq_ofs]; abel
          have := hC xd (ofs x (Pi.single xd (-1))) hm (by rw [e1]; exact hxW)
          rw [this]
    obtain ⟨b, hbs, hbd, hbp, hbW, hbv⟩ := key
    refine ⟨b :: γ, by simp [hlen], fun c hc => ?_, ?_⟩
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨hbs ▸ hxW, hbW⟩
      · exact hγW c hc
    · simp only [Config.hol, List.map_cons, List.prod_cons]
      rw [hbv]
      exact congrArg _ hhol

omit [NeZero N] in
/-- **The holonomy bounds along the paths in `W` are carried** (see the module documentation). -/
theorem hol_bound_push {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)
    (C : Config N (SequenceAverages.N0 G.T)) (Ct : Config N (SequenceAverages.N0 G.T'))
    (hC : ∀ μ x, x ∈ W → x + unit _ μ ∈ W → Ct (G.τ.σ μ) (G.τ.map x) = C μ x) (ℓ : ℕ)
    (hAd : ∀ γ : List (Bond (SequenceAverages.N0 G.T)), (∀ b ∈ γ, b.site ∈ W ∧ b.plus ∈ W) → γ.length ≤ ℓ →
      ∀ Z : Mat, ‖Ad (C.hol γ) Z‖ ≤ 2 * ‖Z‖)
    (γ' : List (Bond (SequenceAverages.N0 G.T'))) (hγ : ∀ b ∈ γ', b.site ∈ G.τ.map '' W ∧ b.plus ∈ G.τ.map '' W)
    (hlen : γ'.length ≤ ℓ) (Z : Mat) : ‖Ad (Ct.hol γ') Z‖ ≤ 2 * ‖Z‖ := by
  obtain ⟨γ, hl, hγW, hh⟩ := path_pullback hW C Ct hC γ' hγ
  rw [hh]
  exact hAd γ hγW (by rw [hl]; exact hlen) Z

end WGrid

end GridMaps
end CoreLean
