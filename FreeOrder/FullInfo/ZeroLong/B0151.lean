import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.MiddleZero
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenZeroLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q151xInput : Cubes := ⟨⟨⟨packedWord(13,45,288230376151711744,0x6000000000000000000000240000000000c000000000030000000000000000000002a000000000120000000000780000000003000000000012000000000060000000000),true⟩,⟨packedWord(13,45,288236973221478400,0x1200000000009000000000018000000000240000000000c00000000003000000000000000000000240000000000f000000000060000000000240000000000c000000000030000000000),true⟩⟩,⟨⟨packedWord(13,0,288230378350734999,0x0),true⟩,⟨packedWord(13,0,288230382748781511,0x0),true⟩⟩,⟨⟨packedWord(13,0,288231475663339520,0x0),true⟩,⟨packedWord(13,0,301424515685023744,0x0),true⟩⟩,⟨⟨packedWord(13,0,288230376151711744,0x0),true⟩,⟨packedWord(13,0,288231475663339520,0x0),true⟩⟩⟩
def q151xLeft : Cubes := (halves 13 q151xInput .r).1
def q151xRight : Cubes := (halves 13 q151xInput .r).2
theorem q151xDone : Fork .long 13 q151xInput q151xLeft q151xRight :=
  Fork.bisect (d:=.r) (by decide +kernel)
end FreeOrder.FullInfo.Packed.GenZeroLong
