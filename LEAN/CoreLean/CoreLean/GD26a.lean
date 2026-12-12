import CoreLean.GD25
import CoreLean.GWC6
import CoreLean.FF8
import CoreLean.GWK8
import CoreLean.GWB3c
import CoreLean.GX1
import CoreLean.GX2
import CoreLean.GX3
import CoreLean.GX4
import CoreLean.GX5
import CoreLean.GX6
import CoreLean.GX7
import CoreLean.GX8

/-! # `lem:g-walks`: the constants of the vector terms depend on the sequence through `L` only

The constants of the families of `K(h_□)G_□h_□`, `P_{□,1}(h_□)G_□h_□`, `h_□G_□h_□` and `𝒢_□` are built from the numbers
of `prop:sf-vector` (`CsV`, `cDec`, `Econj`, `epsQ`, `Kcomp`), of the Hölder bounds (`Kh`, `Khb`) and of the elliptic
bound (`vectorEllipticConstant`), each of which depends on the sequence through `L` only.
* `CPg_congr'`, `CsV_congr`, `Kcomp_congr`, `Econj_congr`, `epsQ_congr`, `cDec_congr`, `etaW_congr`, `gwKv_congr`,
  `gwKg_congr`, `Kh_congr`, `Khb_congr`, `sSFHC_congr`, `gwFh_congr`, `vEC_congr`, `gwCrate_congr`. -/

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SmallFieldDecay CompressedInverse WalkIdentities SFLocal

variable {S T : SeqDom} (h : S.L = T.L) (N : ℕ)

include h

lemma CPg_congr' (δ α : ℝ) : ScalarHyp.CPg S N δ α = ScalarHyp.CPg T N δ α := by
  unfold ScalarHyp.CPg Cg Cd Cv C2 CTh CF Ksf Ksfb Csc
  simp only [c1_congr h, thetaB_congr h, h]

lemma CsV_congr (δ0 α₁ c : ℝ) : CsV S N δ0 α₁ c = CsV T N δ0 α₁ c := by
  unfold CsV
  rw [thetaB_congr h, CPg_congr' h, h]

lemma Kcomp_congr (δ α₁ η : ℝ) : Kcomp S N δ α₁ η = Kcomp T N δ α₁ η := by
  unfold Kcomp KPL KDL ScalarHyp.CPd ScalarHyp.CPdA ScalarHyp.CPdB1 ScalarHyp.CPdB2 ScalarHyp.CPdB3 ScalarHyp.CPdB4 CTd CD
  simp only [CPk_congr h, c1_congr h, thetaB_congr h, CPg_congr' h, CPvU_congr h, Cv_congr h, Cg_congr h,
    Cd_congr h, C2_congr h, CTh_congr h, CF_congr h, Csc_congr h, h]

lemma Econj_congr (δ0 α₁ η δ εQ : ℝ) : Econj S N δ0 α₁ η δ εQ = Econj T N δ0 α₁ η δ εQ := by
  unfold Econj
  rw [Kcomp_congr h, CPvU_congr h, h]

lemma epsQ_congr (C Ko α₁ δ : ℝ) : epsQ S N C Ko α₁ δ = epsQ T N C Ko α₁ δ := by
  unfold epsQ
  rw [h]

lemma cDec_congr (δ0 α₁ η C Ko δ : ℝ) : cDec S N δ0 α₁ η C Ko δ = cDec T N δ0 α₁ η C Ko δ := by
  unfold cDec
  rw [Econj_congr h, epsQ_congr h, h]

lemma etaW_congr (Ko C' α₁ : ℝ) : etaW S N Ko C' α₁ = etaW T N Ko C' α₁ := by
  unfold etaW
  rw [h]

lemma gwKv_congr (KoW CW' Koₜ Cₜ α : ℝ) : gwKv S N KoW CW' Koₜ Cₜ α = gwKv T N KoW CW' Koₜ Cₜ α := by
  unfold gwKv
  rw [etaW_congr h, dsf0_congr h, dsf1_congr h, cDec_congr h, CsV_congr h, Cv_congr h, h]

lemma gwKg_congr (KoW CW' Koₜ Cₜ α : ℝ) : gwKg S N KoW CW' Koₜ Cₜ α = gwKg T N KoW CW' Koₜ Cₜ α := by
  unfold gwKg
  rw [etaW_congr h, dsf0_congr h, dsf1_congr h, cDec_congr h, CsV_congr h, Cg_congr h, h]

lemma Kh_congr (δ Cs CN α₁ β : ℝ) : Kh S N δ Cs CN α₁ β = Kh T N δ Cs CN α₁ β := by
  unfold Kh
  rw [Cd_congr h, C2_congr h, CTh_congr h, h]

lemma Khb_congr (δ Cs CN α₁ β : ℝ) : Khb S N δ Cs CN α₁ β = Khb T N δ Cs CN α₁ β := by
  unfold Khb
  rw [Cd_congr h, C2_congr h, CTh_congr h, h]

lemma sSFHC_congr (d : Bool) (ρ Cs CN α β : ℝ) :
    signedSmallFieldHolderCoeff d S N ρ Cs CN α β = signedSmallFieldHolderCoeff d T N ρ Cs CN α β := by
  unfold signedSmallFieldHolderCoeff
  rw [Kh_congr h, Khb_congr h]

lemma gwFh_congr (KoW CW' Koₜ Cₜ α β : ℝ) : gwFh S N KoW CW' Koₜ Cₜ α β = gwFh T N KoW CW' Koₜ Cₜ α β := by
  unfold gwFh
  rw [etaW_congr h, dsf0_congr h, dsf1_congr h, cDec_congr h, CsV_congr h, sSFHC_congr h, h]

lemma vEC_congr (ω K ρ C1 C2 Bv Bg : ℝ) :
    vectorEllipticConstant S N ω K ρ C1 C2 Bv Bg = vectorEllipticConstant T N ω K ρ C1 C2 Bv Bg := by
  unfold vectorEllipticConstant
  rw [h]

lemma gwCrate_congr : gwCrate S N = gwCrate T N := by
  unfold gwCrate
  rw [thetaC_congrL h, dsf1_congr h]

end WalkFamilies
end CoreLean

end
