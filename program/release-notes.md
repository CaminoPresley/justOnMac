## justOnMac v0.4.4: setup copes with newer versions of Bridgeplay

To update, run justOnMac again with either install option. The game itself runs the same as in v0.4.3.

- **An interrupted update can't repeat forever.** If an update of Bridgeplay stopped partway and Steam then got a newer Bridgeplay another way, setup kept trying to install the older one, which Bridgeplay refuses. Setup now checks which version Steam has, and stops when it's new enough.
- **Setup says what to do when Bridgeplay refuses.** Bridgeplay can update itself, and newer versions sometimes only change Steam from their own window. Setup now says which copy to open, what to do there, and what Bridgeplay said.
- **Setup says what's missing.** If something still isn't ready at the end, setup names it instead of saying "something is still missing". It also notices if Wine's own programs are missing or can't run.
- **More of Bridgeplay's tools work.** Setup and the launcher now read Bridgeplay's own list of tools. Before, they guessed the version of Wine from the tool's name, which is wrong for some, such as `bridgeplay-proton-winecx`.
- **Setup reinstalls Rosetta.** If a macOS update removes it, setup now notices and adds it back. The game can't start without it.
- **Setup follows Bridgeplay to your copy of Steam.** If you chose a copy outside Applications in Bridgeplay's window, setup used to check the wrong one.
- **Fewer downloads.** If Bridgeplay already has a good copy of Apple's graphics, such as from flyOnMac, setup uses it instead of downloading another.

Every release is now tested with a real first setup on a new Mac before it's published. That test starts a stand-in for the game, because it doesn't have a Steam account.
