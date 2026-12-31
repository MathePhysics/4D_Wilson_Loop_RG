module

public import CoreLean.WilsonLoop.Core.RegularTermRead
public import CoreLean.WilsonLoop.Core.ThirdPairRegular

/-!
# The regular terms of the second family at the third configuration

Core, `def:derived-terms`, `prop:chain-membership`(iii): the regular terms of the second family are holomorphic along the pairs of the constructions over one gauge field. A configuration which a term of
the scale `j` reads on a domain in `Λ_j` gives with its current a pair of this class over the gauge field of the pair which is read.

* `StepFrame.ReadsPairData.mem_derivedOver`: the membership.
-/

@[expose] public section

open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal MultiscaleAverages RetainedGauge RetainedUnit RetainedVariational RetainedSmallField PairConcrete WalkFamilies
open Cubes CubeGrid CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

/-- **A configuration which a term reads lies in the class of the second family over the gauge field of its pair** (`prop:chain-membership`(iii)), on a domain in the region `Λ_j` of the label, at the
scales `j ≥ 1`, if its values lie in the complexified group. -/
theorem StepFrame.ReadsPairData.mem_derivedOver {Φ : StepFrame C G} (hΦ : Φ.HasClass) (hn : StepPairNums Φ) {ℓ : Label C n} (f : ℓ.Formation) (hR24 : ∀ i ≤ n, 24 ≤ C.R i)
    (hRM : 3 * (C.L : ℝ) ≤ ((27 * C.L ^ C.eM : ℕ) : ℝ)) {s : PairSize} {𝒬 : Finset (ℕ × Finset (Site C.size))} {j : ℕ} (hj₁ : 1 ≤ j) (hj : j ≤ n) {hjk : j ≤ C.k} {X : Finset (C.pi j hjk).Idx}
    (hΛ : (C.pi j hjk).unionSites X ⊆ ℓ.Λ j) (hW : (C.pi j hjk).unionSites X ⊆ ℓ.support) {R : Config N C.size} (hR : ∀ μ x, R μ x ∈ G.complexified) {P : PairData Φ.D₀.toSeqDom N}
    (h : Φ.ReadsPairData ℓ s 𝒬 j ((C.pi j hjk).unionSites X) R P) :
    (PairOn.ofCurrent (C.spacing 0 : ℂ) Φ.c.hG ((C.pi j hjk).unionSites X) R, P.U.cast Φ.D₀.size_eq_N0.symm) ∈ Φ.Sp.derivedOver j hjk X := by
  obtain ⟨i, Ω, Y, Ub, J, U⟩ := P
  obtain ⟨hPj, hPΩ, hPX, ⟨F, hF⟩, -, -, hU, hJ⟩ := h
  rw [Finset.inter_eq_left.2 hW] at hPX hU hJ
  dsimp only at hPj hPΩ hPX hU hJ
  subst hPj hPX
  have hint : (⟨i, Ω, C.toScales.toTorus ((C.pi i hjk).unionSites X), Ub, J, U⟩ : PairData Φ.D₀.toSeqDom N).IsInterior := fun x hx z hz => by
    change z ∈ Ω i
    rw [hPΩ i le_rfl]
    exact f.mem_Ω_of_dist_le hR24 hj Φ.D₀ (Scales.toTorus_mono hΛ hx) hz
  have hsep : (⟨i, Ω, C.toScales.toTorus ((C.pi i hjk).unionSites X), Ub, J, U⟩ : PairData Φ.D₀.toSeqDom N).IsSeparated :=
    PairData.IsSeparated.of_seq (S := Φ.D₀.toSeqDom) hRM hjk rfl (Ω := ℓ.toDomainSeq.toSeqDom.Ω) hPΩ ℓ.toDomainSeq.toSeqDom.Ω_zero ℓ.toDomainSeq.toSeqDom.sep
  have hdeep := (hF.large hΦ.valid hsep).isDeepPair_third (r₀ := Φ.r₀) (r₁ := Φ.r₁) (c := Φ.cD) (𝓡₀ := Φ.roots) hΦ.le_L hΦ.valid hsep (X := C.toScales.toTorus ((C.pi i hjk).unionSites X)) subset_rfl hint
    (fun l hl => by linarith only [hΦ.third₀ l (hl.trans hjk), hΦ.valid.ρ₀_nonneg l]) fun l hl => by linarith only [hΦ.third₁ l (hl.trans hjk), hΦ.valid.ρ₁_nonneg l]
  obtain ⟨⟨r, tw, P', hin, -⟩, hE⟩ := hF.mem
  have hrep := hn.explicit_rep hj₁ hjk (hΦ.numbers i hjk).torus hint hE hin.formed
  have hX := Φ.D₀.ef_preimage_toTorus ((C.pi i hjk).unionSites X)
  have hbase : (innerPair (restrictPair Φ.D₀.toSeqDom (C.toScales.toTorus ((C.pi i hjk).unionSites X)) Ub J),
      restrictSupport Φ.D₀.toSeqDom (RetainedSmallField.fineSet Φ.D₀.toSeqDom (C.toScales.toTorus ((C.pi i hjk).unionSites X))) U) ∈
        orbitOver Φ.Q₀ Φ.ρ Φ.r₀ Φ.r₁ Φ.cD Φ.roots Φ.roots i Φ.c.ᾱ₀ Φ.c.ᾱ₁ (C.toScales.toTorus ((C.pi i hjk).unionSites X)) :=
    derivedOver_subset_orbitOver ⟨_, _, hdeep, rfl, fun b hb => ite_eq_left hb, rfl, _, hrep⟩
  rw [hΦ.derivedOver_eq i hjk]
  have hUc : torusConfig Φ.D₀ hjk X (U.cast Φ.D₀.size_eq_N0.symm) = restrictSupport Φ.D₀.toSeqDom (RetainedSmallField.fineSet Φ.D₀.toSeqDom (C.toScales.toTorus ((C.pi i hjk).unionSites X))) U :=
    funext fun b => by
      obtain ⟨c, rfl⟩ := (bondsInEquivOfEq hX).surjective b
      rw [torusConfig_apply]
      have h₂ := Config.cast_apply_cast Φ.D₀.size_eq_N0.symm U c.1.1 (c.1.2.cast Φ.D₀.size_eq_N0)
      rw [Site.cast_symm_cast] at h₂
      exact h₂
  change (pairOnEquiv hX (PairOn.ofCurrent (C.spacing 0 : ℂ) Φ.c.hG ((C.pi i hjk).unionSites X) R), torusConfig Φ.D₀ hjk X (U.cast Φ.D₀.size_eq_N0.symm)) ∈
    orbitOver Φ.Q₀ Φ.ρ Φ.r₀ Φ.r₁ Φ.cD Φ.roots Φ.roots i Φ.c.ᾱ₀ Φ.c.ᾱ₁ (C.toScales.toTorus ((C.pi i hjk).unionSites X))
  rw [hUc]
  refine orbitOver_congr_interior hbase (funext fun b => ?_) (fun b hb => ?_) fun b => ?_ <;> obtain ⟨c, rfl⟩ := (bondsInEquivOfEq hX).surjective b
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
