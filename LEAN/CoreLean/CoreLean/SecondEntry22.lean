module

public import CoreLean.GridU17
public import CoreLean.RealWalkFamiliesII
public import CoreLean.SecondEntry12

@[expose] public section

/-! # `lem:second-entry`, SE22: the real versions

The operation (6) of the proof of the lemma: the conjugates `q̄`, `q̄'` of `lem:real-walk-families` (`Quad.conj`) have
the same configuration `𝐔̄` and satisfy `eq:same-second-entry`, because `D_𝐔̄ f^* = (D_𝐔 f)^*` and
`D^*_𝐔̄ K^* = (D^*_𝐔 K)^*` (`Dfw_conjCfg`, `Dbw_conjCfg`, the spacing `a₀` being real): the second entry of the conjugate is
the adjoint of the second entry (`Quad.J_conj`). So a family with the property (i), on local domains invariant under the
conjugation and with quadruples whose conjugates are again quadruples of the core (`hOk`), has a real version with the
property (i) (`SEProper.real`); the conjugation preserves `VOk` (`vOk_conj`).
-/

open Set
open scoped Matrix.Norms.L2Operator Classical

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity GridMaps ConjAlgebra Matrix

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

lemma inv_smul_conjTranspose {a : ℂ} (ha : star a = a) (M : Mat) : (a⁻¹ • M)ᴴ = a⁻¹ • Mᴴ := by
  rw [Matrix.conjTranspose_smul, star_inv₀, ha]

/-- `D_𝐔̄ f^* = (D_𝐔 f)^*` for a real spacing. -/
lemma Dfw_conjCfg {S : SeqDom} {a : ℂ} (ha : star a = a) (U : Config N (SequenceAverages.N0 S)) (μ : Fin 4)
    (f : Form0 N (SequenceAverages.N0 S)) (x : Site (SequenceAverages.N0 S)) :
    Dfw a (conjCfg U) μ (fun y => (f y)ᴴ) x = (Dfw a U μ f x)ᴴ := by
  have hc : conjCfg U μ x = conjU (U μ x) := rfl
  simp only [Dfw, hc, Ad_conjU, Matrix.conjTranspose_sub, inv_smul_conjTranspose ha]

/-- `D^*_𝐔̄ f^* = (D^*_𝐔 f)^*` for a real spacing. -/
lemma Dbw_conjCfg {S : SeqDom} {a : ℂ} (ha : star a = a) (U : Config N (SequenceAverages.N0 S)) (μ : Fin 4)
    (f : Form0 N (SequenceAverages.N0 S)) (x : Site (SequenceAverages.N0 S)) :
    Dbw a (conjCfg U) μ (fun y => (f y)ᴴ) x = (Dbw a U μ f x)ᴴ := by
  rw [Dbw_eq_neg_Ad, Dbw_eq_neg_Ad, Dfw_conjCfg ha]
  have hc : (conjCfg U μ (x - unit _ μ))⁻¹ = conjU (U μ (x - unit _ μ))⁻¹ := by
    show (conjU (U μ (x - unit _ μ)))⁻¹ = _
    rw [conjU_inv]
  rw [hc, Ad_conjU, Matrix.conjTranspose_neg]

variable {S : SeqDom}

lemma aC_star : star (PairConcrete.aC S) = PairConcrete.aC S := Complex.conj_ofReal _

/-- **The second entry of the conjugate quadruple is the adjoint of the second entry.** -/
lemma Quad.J_conj (Φ : Quad S N) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    Φ.conj.J μ x = (Φ.J μ x)ᴴ := by
  have hD0 : ∀ (V : Config N (SequenceAverages.N0 S)) (f : Form0 N (SequenceAverages.N0 S)),
      D0 (PairConcrete.aC S) V f μ x = Dfw (PairConcrete.aC S) V μ f x := fun _ _ => rfl
  have hDs2 : ∀ (V : Config N (SequenceAverages.N0 S)) (F : Form2 N (SequenceAverages.N0 S)),
      Ds2 (PairConcrete.aC S) V F μ x = ∑ ν, if ν ≠ μ then Dbw (PairConcrete.aC S) V ν (F ν μ) x else 0 :=
    fun _ _ => rfl
  have e1 : Φ.conj.J μ x = Ds2 (PairConcrete.aC S) (conjCfg Φ.U) (fun μ ν y => (Φ.K μ ν y)ᴴ) μ x +
      D0 (PairConcrete.aC S) (conjCfg Φ.U) (fun y => (Φ.ψ y)ᴴ) μ x + (Φ.p μ x)ᴴ := rfl
  have e2 : Φ.J μ x = Ds2 (PairConcrete.aC S) Φ.U Φ.K μ x + D0 (PairConcrete.aC S) Φ.U Φ.ψ μ x + Φ.p μ x := rfl
  have hsum : (∑ ν, if ν ≠ μ then Dbw (PairConcrete.aC S) (conjCfg Φ.U) ν (fun y => (Φ.K ν μ y)ᴴ) x else 0) =
      (∑ ν, if ν ≠ μ then Dbw (PairConcrete.aC S) Φ.U ν (Φ.K ν μ) x else 0)ᴴ := by
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases hν : ν ≠ μ
    · rw [if_pos hν, if_pos hν]
      exact Dbw_conjCfg aC_star Φ.U ν (Φ.K ν μ) x
    · rw [if_neg hν, if_neg hν, Matrix.conjTranspose_zero]
  rw [e1, e2, Matrix.conjTranspose_add, Matrix.conjTranspose_add, hD0, hD0, Dfw_conjCfg aC_star, hDs2, hDs2, hsum]

/-- **The agreement of the second entries passes to the conjugates.** -/
lemma JAgree.conj {Y : Set (Site (SequenceAverages.N0 S))} {Φ Φ' : Quad S N} (h : JAgree Y Φ Φ') :
    JAgree Y Φ.conj Φ'.conj := fun μ x hx => by
  rw [Quad.J_conj, Quad.J_conj, h μ x hx]

/-- **The conjugation preserves the quadruples of the core.** -/
lemma vOk_conj {G : GaugeGroup N} {Φ : Quad S N} (h : VOk G Φ) : VOk G Φ.conj :=
  ⟨fun μ x => conjU_mem_complexified (h.1 μ x), fun μ ν x => by
    show (Φ.K ν μ x)ᴴ = -(Φ.K μ ν x)ᴴ
    rw [h.2, Matrix.conjTranspose_neg]⟩

/-- **The real version of a proper family is proper.** -/
theorem SEProper.real {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
    {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    {Ok : Quad S N → Prop} {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] {κ₁ : ObjKind (N := N) (S := S) E₁} {κ₂ : ObjKind (N := N) (S := S) E₂} (c₁ : κ₁.ConjStr)
    (c₂ : κ₂.ConjStr) (h𝔔 : ConjInvariant 𝔔) (hOk : ∀ Φ, Ok Φ → Ok Φ.conj) {I : Type*} {ω : I → RWalk hD RW}
    {K : I → Quad S N → E₁ →L[ℂ] E₂} (h : SEProper 𝔔 Ok ω K) : SEProper 𝔔 Ok ω (realTerm c₁ c₂ K) := by
  intro ι Φ Φ' hO hO' hΦ hΦ' hU hJ
  have h1 := h ι Φ Φ' hO hO' hΦ hΦ' hU hJ
  have h2 := h ι Φ.conj Φ'.conj (hOk _ hO) (hOk _ hO') (hΦ.conj h𝔔) (hΦ'.conj h𝔔)
    (by show conjCfg Φ'.U = conjCfg Φ.U; rw [hU]) (JAgree.conj hJ)
  unfold realTerm
  rw [h1, h2]

end WalkFamilies
end CoreLean
