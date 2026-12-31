module

public import CoreLean.WilsonLoop.Core.ChainExcess
public import CoreLean.WilsonLoop.Core.ThirdPairRead

/-!
# The regular terms at the third configuration

Core, `prop:chain-membership`(i), `lem:sets-in-spaces`: the regular terms of the scale `j` are defined on the space `𝔘^c_j(X; ᾱ₀, ᾱ₁)`. A configuration which is read by the terms of the scale `j` on `X` lies in
this space: the pair of the constructions is a representative over its gauge field, and the space reads the second entry at the interior bonds of `X` only.
-/

@[expose] public section

open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal MultiscaleAverages RetainedGauge RetainedUnit RetainedVariational RetainedSmallField PairConcrete WalkFamilies
open Cubes CubeGrid CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

/-- **A configuration which a term reads lies in the space of the regular terms** (`prop:chain-membership`(i)), on a domain in the region `Λ_j` of the label, at the scales `j ≥ 1`, if its values lie
in the complexified group. -/
theorem StepFrame.IsReadPair.mem_regularPairs {Φ : StepFrame C G} (hΦ : Φ.HasClass) (hn : StepPairNums Φ) {ℓ : Label C n} (f : ℓ.Formation) (hR24 : ∀ i ≤ n, 24 ≤ C.R i) {s : PairSize}
    {𝒬 : Finset (ℕ × Finset (Site C.size))} {j : ℕ} (hj₁ : 1 ≤ j) (hj : j ≤ n) {hjk : j ≤ C.k} {X : Finset (C.pi j hjk).Idx} (hΛ : (C.pi j hjk).unionSites X ⊆ ℓ.Λ j)
    (hW : (C.pi j hjk).unionSites X ⊆ ℓ.support) {R : Config N C.size} (hR : ∀ μ x, R μ x ∈ G.complexified) (h : Φ.IsReadPair ℓ s 𝒬 j ((C.pi j hjk).unionSites X) R) :
    PairOn.ofCurrent (C.spacing 0 : ℂ) Φ.c.hG ((C.pi j hjk).unionSites X) R ∈ Φ.Sp.regularPairs Φ.c j hjk X := by
  obtain ⟨⟨i, Ω, Y, Ub, J, U⟩, hPj, hPΩ, hPX, ⟨F, hF⟩, -, -, hU, hJ⟩ := h
  rw [Finset.inter_eq_left.2 hW] at hPX hU hJ
  dsimp only at hPj hPΩ hPX hU hJ
  subst hPj hPX
  have hint : (⟨i, Ω, C.toScales.toTorus ((C.pi i hjk).unionSites X), Ub, J, U⟩ : PairData Φ.D₀.toSeqDom N).IsInterior := fun x hx z hz => by
    change z ∈ Ω i
    rw [hPΩ i le_rfl]
    exact f.mem_Ω_of_dist_le hR24 hj Φ.D₀ (Scales.toTorus_mono hΛ hx) hz
  obtain ⟨⟨r, tw, P', hin, -⟩, hE⟩ := hF.mem
  have hrep := hn.explicit_rep hj₁ hjk (hΦ.numbers i hjk).torus hint hE hin.formed
  have hX := Φ.D₀.ef_preimage_toTorus ((C.pi i hjk).unionSites X)
  refine hΦ.regular_of_mem i hjk X _ ⟨_, _, hrep.congr_interior (funext fun b => ?_) (fun b hb => ?_) fun b => ?_⟩ <;> obtain ⟨c, rfl⟩ := (bondsInEquivOfEq hX).surjective b
  · change (PairOn.ofCurrent (C.spacing 0 : ℂ) Φ.c.hG ((C.pi i hjk).unionSites X) R).U ((bondsInEquivOfEq hX).symm (bondsInEquivOfEq hX c)) = Ub c.1.1 (c.1.2.cast Φ.D₀.size_eq_N0)
    rw [Equiv.symm_apply_apply]
    exact hU c.1 c.2
  · change (PairOn.ofCurrent (C.spacing 0 : ℂ) Φ.c.hG ((C.pi i hjk).unionSites X) R).J ((bondsInEquivOfEq hX).symm (bondsInEquivOfEq hX c)) = if _ then J c.1.1 (c.1.2.cast Φ.D₀.size_eq_N0) else 0
    rw [Equiv.symm_apply_apply]
    refine Eq.trans ?_ (ite_eq_left hb).symm
    exact hJ c.1 ((isInteriorBond_fineSet_cast_iff hX).1 hb)
  · exact current_mem_lieC_of_mem_bondsIn (X := Finset.univ) _ Φ.c.hG (fun b _ => hR b.1 b.2) (mem_innerBondsIn.2 fun _ _ => ⟨plaqIn_coe_iff.1 ⟨by simp, by simp, by simp, by simp⟩, plaqIn_coe_iff.1 ⟨by simp, by simp, by simp, by simp⟩⟩)

end CoreLean.WilsonLoop

end
