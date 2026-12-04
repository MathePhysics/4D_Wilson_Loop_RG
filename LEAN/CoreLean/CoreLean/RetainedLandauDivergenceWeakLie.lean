import CoreLean.RetainedLandauDivergence

/-! Lie-algebra preservation of the weak vertex sources. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SFBounds PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "TwoForms" => Form2 N (SequenceAverages.N0 S)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3100000 in
-- Each summand consists of commutators, differences and transports in the complexified group.
/-- Both weak sources of the divergence-form vertex take values in the
complexified Lie algebra when the current components and test field do. -/
theorem retained_landau_weak_sources_mem_lieC {G : GaugeGroup N} (hG : G.LieInput)
    (V : Config N (SequenceAverages.N0 S)) (hV : ∀ i x, V i x ∈ G.complexified)
    (A : Forms) (lam : Scalars) (K : TwoForms) (ψ : Scalars) (p : Forms)
    (hA : ∀ i x, A i x ∈ G.lieC) (hlam : ∀ x, lam x ∈ G.lieC)
    (hK : ∀ i j x, K i j x ∈ G.lieC) (hψ : ∀ x, ψ x ∈ G.lieC) (hp : ∀ i x, p i x ∈ G.lieC) :
    (∀ x, k0V (aC S) V A lam K ψ p x ∈ G.lieC) ∧
    ∀ i x, kV (aC S) V A lam K ψ p i x ∈ G.lieC := by
  let L := GaugeGroup.lieCSubmodule hG
  let a := aC S
  have hBrk {X Y : Mat} (hX : X ∈ L) (hY : Y ∈ L) : brk X Y ∈ L :=
    GaugeGroup.commutator_mem_lieC hG hX hY
  have hAd {W : Matˣ} (hW : W ∈ G.complexified) {X : Mat} (hX : X ∈ L) : Ad W X ∈ L :=
    GaugeGroup.Ad_mem_lieC hG hW hX
  have hAdB (i : Fin 4) (x : Fine) {X : Mat} (hX : X ∈ L) : Ad (V i x)⁻¹ X ∈ L :=
    hAd (G.complexified.inv_mem (hV i x)) hX
  have hAdF (i : Fin 4) (x : Fine) {X : Mat} (hX : X ∈ L) : Ad (V i x) X ∈ L :=
    hAd (hV i x) hX
  have hDfw (i : Fin 4) (f : Scalars) (hf : ∀ x, f x ∈ L) (x : Fine) : Dfw a V i f x ∈ L :=
    L.smul_mem _ (L.sub_mem (hAdF i x (hf _)) (hf x))
  have hDbw (i : Fin 4) (f : Scalars) (hf : ∀ x, f x ∈ L) (x : Fine) : Dbw a V i f x ∈ L := by
    rw [Dbw_eq_neg_Ad_Dfw]
    exact L.neg_mem (hAdB i (x - unit _ i) (hDfw i f hf _))
  have hD1 (i j : Fin 4) (x : Fine) : D1 a V (D0 a V lam) i j x ∈ L :=
    L.sub_mem (hDfw i _ (hDfw j lam hlam) x) (hDfw j _ (hDfw i lam hlam) x)
  have hPlaq (i j : Fin 4) (x : Fine) : plaq V i j x ∈ G.complexified := by
    rw [plaq_eq]
    exact G.complexified.mul_mem
      (G.complexified.mul_mem (G.complexified.mul_mem (hV i x) (hV j _))
        (G.complexified.inv_mem (hV i _))) (G.complexified.inv_mem (hV j x))
  have hκ (i j : Fin 4) (f : Scalars) (hf : ∀ x, f x ∈ L) (x : Fine) : kappaT a V i j f x ∈ L := by
    let z := x - unit _ i - unit _ j
    exact L.smul_mem _ (hAd (G.complexified.inv_mem (G.complexified.mul_mem (hV j z) (hV i _)))
      (L.sub_mem (hAd (G.complexified.inv_mem (hPlaq i j z)) (hf z)) (hf z)))
  have hX (i : Fin 4) (x : Fine) : Xv a V A lam i x ∈ L :=
    L.sub_mem (L.smul_mem _ (hA i x)) (L.smul_mem _ (hDfw i lam hlam x))
  have hY (i : Fin 4) (x : Fine) : Yv a A lam i x ∈ L :=
    L.add_mem (L.smul_mem _ (hA i x)) (L.smul_mem _ (hlam x))
  constructor
  · intro x
    have hK0 : k0K a V A lam K x ∈ L := by
      unfold k0K
      refine L.sum_mem fun i _ => L.sum_mem fun j _ => ?_
      split_ifs
      · refine L.add_mem (L.add_mem ?_ ?_) ?_
        · exact hBrk (L.smul_mem _ (hDfw i (A j) (hA j) x)) (hK i j x)
        · exact L.smul_mem _ (hBrk (L.smul_mem _ (hD1 i j x)) (hK i j x))
        · exact L.smul_mem _ (hκ i j _ (fun z => hBrk (L.smul_mem _ (hlam z)) (hK i j z)) x)
      · exact L.zero_mem
    have hψ0 : k0psi a V A lam ψ x ∈ L :=
      L.sum_mem fun i _ => hBrk (hDbw i _ (hX i) x) (hψ x)
    exact L.add_mem (L.add_mem hK0 hψ0) (L.sum_mem fun i _ => hBrk (hX i x) (hp i x))
  · intro i x
    have hK1 : kK1 a V A lam K i x ∈ L := by
      unfold kK1
      refine L.sum_mem fun j _ => ?_
      split_ifs
      · exact L.add_mem (hBrk (hX j x) (hK i j x))
          (hBrk (L.smul_mem _ (hDfw i _ (hX j) x)) (hK i j x))
      · exact L.zero_mem
    have hK2 : kK2 a V A lam K i x ∈ L := by
      unfold kK2
      refine L.sum_mem fun j _ => ?_
      split_ifs
      · let z := x - unit _ j
        exact L.add_mem (L.add_mem (hBrk (hDfw j _ (hY i) x) (hK j i x))
          (L.sub_mem (hAdB j z (hBrk (L.smul_mem _ (hA i z)) (hK j i z)))
            (hBrk (L.smul_mem _ (hA i x)) (hK j i x))))
          (L.sub_mem (hAdB j z (hBrk (hDfw j _ (hY i) z) (hK j i z)))
            (hBrk (hDfw j _ (hY i) x) (hK j i x)))
      · exact L.zero_mem
    have hψ1 : kpsi a V A lam ψ i x ∈ L := by
      unfold kpsi
      let z := x + unit _ i
      exact L.add_mem (L.add_mem (L.add_mem (L.add_mem
        (L.neg_mem (hAdF i x (hBrk (hX i z) (hψ z))))
        (L.neg_mem (hAdF i x (hBrk (L.smul_mem _ (hDbw i _ (hX i) z)) (hψ z)))))
        (L.sub_mem (hAdF i x (hBrk (L.smul_mem _ (hA i z)) (hψ z)))
          (hBrk (L.smul_mem _ (hA i x)) (hψ x))))
        (hBrk (hDbw i _ (hY i) x) (hψ x)))
        (L.sub_mem (hAdF i x (hBrk (hDbw i _ (hY i) z) (hψ z)))
          (hBrk (hDbw i _ (hY i) x) (hψ x)))
    exact L.add_mem (L.add_mem (L.add_mem hK1 hK2) hψ1) (hBrk (hY i x) (hp i x))

end

end CoreLean.WalkLocal
