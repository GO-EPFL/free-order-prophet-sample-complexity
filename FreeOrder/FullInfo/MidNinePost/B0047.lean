import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page03
import FreeOrder.FullInfo.AuxGrid.Page04
import FreeOrder.FullInfo.AuxGrid.Page06
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.PriceGrid.Page10
import FreeOrder.FullInfo.MidNinePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.BatchLinks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenMidNinePost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q47xInput : Cubes := ⟨⟨⟨0x0400051000000000,true⟩,⟨0x0400054000000000,true⟩⟩,⟨⟨0x0400001b22d0e560,true⟩,⟨0x04000023d70a3d71,true⟩⟩,⟨⟨0x0400085c7cfb2b8b,true⟩,⟨0x04000ad0a6a43a0f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000235b9b5559b,true⟩⟩⟩
theorem q47xSmall : Oracle.Done pMidNine .post ⟨⟨5566277615616,5772436045824⟩,⟨116548232544,153931627889⟩,⟨9193326848907,11891265255951⟩,⟨1099511627776,2429772191131⟩⟩ 1 :=
  Oracle.stop ⟨⟨⟨5566277615616,5772436045824⟩,⟨116548232544,153931627889⟩,⟨9193326848907,11891265255951⟩,⟨1099511627776,2429772191131⟩⟩,⟨5769707335,6959596207⟩,⟨1057319075771,1063450956933⟩,⟨3901500479778,4797943399842⟩,⟨13998038944,31633839580⟩,⟨955628461148,1024430288879⟩,⟨974492645982,1664777135838⟩,⟨48242150435,75268330486⟩,⟨1099511627776,2429772191131⟩,⟨1099511627776,1099511627776⟩,⟨101665028371,131500363197⟩,⟨669697157077,1475050462269⟩,⟨998535355335,2400388571912⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q47xDone : Solved pMidNine .post 1 1 q47xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q47xInput.get 0) (y:=⟨⟨5566277615616,5772436045824⟩,⟨116548232544,153931627889⟩,⟨9193326848907,11891265255951⟩,⟨1099511627776,2429772191131⟩⟩) (by decide +kernel)]
  exact q47xSmall
end FreeOrder.FullInfo.Packed.GenMidNinePost
